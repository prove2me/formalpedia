-- Prove2me | solution 1 for BackreferenceMatching.SubstringIndex.ContextQueries.Native.prepare_base_native
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-02T06:50:29.401913+00:00
-- url     : https://prove2.me/submissions/dea4634d-c08d-4b89-a294-c4ae60dfd8fd

import Definitions.hex_a3.hex_a8.Def_BackreferenceMatching_Algorithms
import Definitions.hex_49.hex_54.Def_BackreferenceMatching_Languages
import Definitions.hex_81.hex_67.Def_BackreferenceMatching_OneUseNormalizer
import Definitions.hex_22.hex_2a.Def_BodlaenderKloks_TreeDecompositionPrograms
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Fin
import Mathlib.Computability.NFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Sort
import Mathlib.Computability.RegularExpressions
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Count
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Find
import Definitions.hex_83.hex_64.Def_BackreferenceMatching_TextIndexWorkspace

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-
The bounded IMP compiler is adapted from lax-archive/lax-submissions, word-ram, revision 9394e531cc51cb67a0214bca3f9264dfe97ba5c7. The functional list lemmas are adapted from yuvalyitz/treewidth-lax, revision b6743cf02087f552d8f023581f4718e68c42e444.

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
      submitted to Licensor for inclusion in the Work by the copyright owner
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
      on behalf of whom a Contribution has been received by Licensor and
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
          within such NOTICE file, excluding those notices that do not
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

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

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

namespace BackreferenceMatching.RangeProduct
end BackreferenceMatching.RangeProduct
namespace BackreferenceMatching.Repetition.IndexRAM
end BackreferenceMatching.Repetition.IndexRAM

namespace BackreferenceMatching.SubstringIndex.BoundaryHistory
end BackreferenceMatching.SubstringIndex.BoundaryHistory

-- BackreferenceMatching.WordRAM.Imp
section
namespace Lax808846Proofs.Imp
@[simp] theorem Bop.apply_add (m n : ℕ) : Bop.add.apply m n = m + n := rfl
@[simp] theorem Bop.apply_sub (m n : ℕ) : Bop.sub.apply m n = m - n := rfl
@[simp] theorem Bop.apply_mul (m n : ℕ) : Bop.mul.apply m n = m * n := rfl
@[simp] theorem Bop.apply_div (m n : ℕ) : Bop.div.apply m n = m / n := rfl
@[simp] theorem Bop.apply_and (m n : ℕ) : Bop.and.apply m n = Nat.land m n := rfl
@[simp] theorem Bop.apply_or (m n : ℕ) : Bop.or.apply m n = Nat.lor m n := rfl
@[simp] theorem Bop.apply_xor (m n : ℕ) : Bop.xor.apply m n = Nat.xor m n := rfl
@[simp] theorem Bop.apply_shiftl (m n : ℕ) : Bop.shiftl.apply m n = m * 2 ^ n := rfl
@[simp] theorem Bop.apply_shiftr (m n : ℕ) : Bop.shiftr.apply m n = m / 2 ^ n := rfl
/-- The value of an expression, or `none` if an array is read out of
range. -/
def Expr.eval : Expr → Env → Option ℕ
  | lit n, _ => some n
  | var x, σ => some (σ.vars x)
  | get a i, σ => (i.eval σ).bind fun k => (σ.arrs a)[k]?
  | bin op e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => op.apply m n
/-- Whether a condition holds, or `none` if an array is read out of
range. -/
def Cond.eval : Cond → Env → Option Bool
  | eq e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => m == n
  | lt e f, σ => (e.eval σ).bind fun m => (f.eval σ).map fun n => decide (m < n)
/-- `BigStep c σ σ' k`: running `c` in `σ` terminates in `σ'` at cost
`k`. There is no derivation when an array is accessed out of range, so
such a program is stuck rather than continuing with a default value. -/
inductive BigStep : Com → Env → Env → ℕ → Prop
  /-- `skip` changes nothing. -/
  | skip {σ : Env} : BigStep .skip σ σ 1
  /-- An assignment evaluates its expression and updates the
  variable. -/
  | assign {σ : Env} {x : String} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.assign x e) σ (σ.setVar x v) (1 + e.size)
  /-- A store evaluates position and value and updates the array; it
  requires the position to be in range. -/
  | store {σ : Env} {a : String} {i e : Expr} {k v : ℕ}
      (hi : i.eval σ = some k) (he : e.eval σ = some v)
      (hk : k < (σ.arrs a).length) :
      BigStep (.store a i e) σ (σ.setArr a k v) (1 + i.size + e.size)
  /-- Costs of a sequence add up. -/
  | seq {c d : Com} {σ σ' σ'' : Env} {k k' : ℕ} :
      BigStep c σ σ' k → BigStep d σ' σ'' k' →
      BigStep (.seq c d) σ σ'' (k + k')
  /-- A conditional whose condition holds runs its first branch. -/
  | ite_true {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A conditional whose condition fails runs its second branch. -/
  | ite_false {b : Cond} {c d : Com} {σ σ' : Env} {k : ℕ}
      (hb : b.eval σ = some false) (hd : BigStep d σ σ' k) :
      BigStep (.ite b c d) σ σ' (1 + b.size + k)
  /-- A loop whose condition holds runs its body once and then again. -/
  | while_true {b : Cond} {c : Com} {σ σ' σ'' : Env} {k k' : ℕ}
      (hb : b.eval σ = some true) (hc : BigStep c σ σ' k)
      (hw : BigStep (.while b c) σ' σ'' k') :
      BigStep (.while b c) σ σ'' (1 + b.size + k + k')
  /-- A loop whose condition fails does nothing. -/
  | while_false {b : Cond} {c : Com} {σ : Env} (hb : b.eval σ = some false) :
      BigStep (.while b c) σ σ (1 + b.size)
  /-- A read takes the next number off the input; there is no
  derivation once the input is exhausted, just as the machine halts on
  a read from an exhausted tape. -/
  | read {σ : Env} {x : String} {v : ℕ} {rest : List ℕ} (h : σ.inp = v :: rest) :
      BigStep (.read x) σ { σ.setVar x v with inp := rest } 1
  /-- A write appends the value of its expression to the output. -/
  | write {σ : Env} {e : Expr} {v : ℕ} (h : e.eval σ = some v) :
      BigStep (.write e) σ { σ with out := σ.out ++ [v] } (1 + e.size)
end Lax808846Proofs.Imp
end

-- BackreferenceMatching.WordRAM.Bounds
section
namespace Lax808846Proofs.Imp
theorem fit_eq_some {B v u : ℕ} : fit B v = some u ↔ u = v ∧ v < B := by
  constructor
  · intro h
    by_cases hv : v < B
    · rw [fit, if_pos hv] at h
      exact ⟨(Option.some.inj h).symm, hv⟩
    · rw [fit, if_neg hv] at h; exact absurd h (by simp)
  · rintro ⟨rfl, h⟩; rw [fit, if_pos h]
theorem fit_self {B v : ℕ} (h : v < B) : fit B v = some v := by rw [fit, if_pos h]
/-- Bounded evaluation is evaluation, and its value is below `B`. The
two halves are used separately and are stated separately below; they
are proved together because the induction needs both. -/
theorem Expr.eval_and_lt_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v ∧ v < B := by
  induction e generalizing v with
  | lit n =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | var x =>
      rw [Expr.evalB, fit_eq_some] at h
      obtain ⟨rfl, hn⟩ := h
      exact ⟨rfl, hn⟩
  | get a i ih =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨k, hk, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ih hk).1]; exact hu, hlt⟩
  | bin op e f ihe ihf =>
      rw [Expr.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨n, hn, h⟩ := h
      rw [fit_eq_some] at h
      obtain ⟨rfl, hlt⟩ := h
      exact ⟨by rw [Expr.eval, (ihe hm).1, (ihf hn).1]; rfl, hlt⟩
/-- Bounded evaluation is evaluation. -/
theorem Expr.eval_of_evalB {B : ℕ} {σ : Env} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) : e.eval σ = some v := (eval_and_lt_of_evalB h).1
theorem Cond.eval_of_evalB {B : ℕ} {σ : Env} {b : Cond} {r : Bool}
    (h : b.evalB B σ = some r) : b.eval σ = some r := by
  cases b with
  | eq e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl
  | lt e f =>
      rw [Cond.evalB, Option.bind_eq_some_iff] at h
      obtain ⟨m, hm, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨n, hn, rfl⟩ := h
      rw [Cond.eval, Expr.eval_of_evalB hm, Expr.eval_of_evalB hn]; rfl
/-- A bounded derivation is a derivation: same final environment, same
cost. This is how functional correctness and cost, proved once against
the unbounded reference semantics, are available to a user who works
with the bounded one. -/
theorem BigStepB.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStepB B c σ σ' k) : BigStep c σ σ' k := by
  induction h with
  | skip => exact .skip
  | assign h => exact .assign (Expr.eval_of_evalB h)
  | store hi he hk => exact .store (Expr.eval_of_evalB hi) (Expr.eval_of_evalB he) hk
  | seq _ _ ih ih' => exact .seq ih ih'
  | ite_true hb _ ih => exact .ite_true (Cond.eval_of_evalB hb) ih
  | ite_false hb _ ih => exact .ite_false (Cond.eval_of_evalB hb) ih
  | while_true hb _ _ ih ih' => exact .while_true (Cond.eval_of_evalB hb) ih ih'
  | while_false hb => exact .while_false (Cond.eval_of_evalB hb)
  | read h => exact .read h
  | write h => exact .write (Expr.eval_of_evalB h)
end Lax808846Proofs.Imp
end

-- BackreferenceMatching.WordRAM.Reasoning
section
namespace Lax808846Proofs.Reasoning
open Lax808846Proofs.Imp Lax808846Proofs.Compile
@[simp] theorem vars_setVar (σ : Env) (x : String) (v : ℕ) (y : String) :
    (σ.setVar x v).vars y = if y = x then v else σ.vars y := rfl
@[simp] theorem arrs_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).arrs = σ.arrs := rfl
@[simp] theorem inp_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).inp = σ.inp := rfl
@[simp] theorem out_setVar (σ : Env) (x : String) (v : ℕ) :
    (σ.setVar x v).out = σ.out := rfl
@[simp] theorem vars_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).vars = σ.vars := rfl
@[simp] theorem arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    (σ.setArr a i v).arrs b = if b = a then (σ.arrs a).set i v else σ.arrs b := rfl
@[simp] theorem inp_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).inp = σ.inp := rfl
@[simp] theorem out_setArr (σ : Env) (a : String) (i v : ℕ) :
    (σ.setArr a i v).out = σ.out := rfl
/-- A store never changes the length of any array, which is what the
range condition of the next store is about. -/
@[simp] theorem length_arrs_setArr (σ : Env) (a : String) (i v : ℕ) (b : String) :
    ((σ.setArr a i v).arrs b).length = (σ.arrs b).length := by
  rw [arrs_setArr]; split
  · subst_vars; exact List.length_set ..
  · rfl
@[simp] theorem evalB_lit_iff {B n v : ℕ} {σ : Env} :
    (Expr.lit n).evalB B σ = some v ↔ v = n ∧ n < B := by
  rw [Expr.evalB, fit_eq_some]
@[simp] theorem evalB_var_iff {B : ℕ} {x : String} {σ : Env} {v : ℕ} :
    (Expr.var x).evalB B σ = some v ↔ v = σ.vars x ∧ σ.vars x < B := by
  rw [Expr.evalB, fit_eq_some]
@[simp] theorem evalB_condEq_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.eq e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = (m == n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩
@[simp] theorem evalB_condLt_iff {B : ℕ} {e f : Expr} {σ : Env} {r : Bool} :
    (Cond.lt e f).evalB B σ = some r ↔
      ∃ m n, e.evalB B σ = some m ∧ f.evalB B σ = some n ∧ r = decide (m < n) := by
  rw [Cond.evalB]
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨m, hm, n, hn, rfl⟩; exact ⟨m, n, hm, hn, rfl⟩
  · rintro ⟨m, n, hm, hn, rfl⟩; exact ⟨m, hm, n, hn, rfl⟩
theorem evalB_lit {B n : ℕ} {σ : Env} (h : n < B) : (Expr.lit n).evalB B σ = some n :=
  fit_self h
theorem evalB_var {B : ℕ} {x : String} {σ : Env} (h : σ.vars x < B) :
    (Expr.var x).evalB B σ = some (σ.vars x) := fit_self h
theorem evalB_get {B : ℕ} {a : String} {i : Expr} {σ : Env} {k v : ℕ}
    (hi : i.evalB B σ = some k) (hk : (σ.arrs a)[k]? = some v) (hv : v < B) :
    (Expr.get a i).evalB B σ = some v := by
  rw [Expr.evalB, hi, Option.bind_some, hk, Option.bind_some, fit_self hv]
theorem evalB_bin {B : ℕ} {op : Bop} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) (h : op.apply m n < B) :
    (Expr.bin op e f).evalB B σ = some (op.apply m n) := by
  rw [Expr.evalB, he, Option.bind_some, hf, Option.bind_some, fit_self h]
theorem evalB_condEq {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.eq e f).evalB B σ = some (m == n) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]
theorem evalB_condLt {B : ℕ} {e f : Expr} {σ : Env} {m n : ℕ}
    (he : e.evalB B σ = some m) (hf : f.evalB B σ = some n) :
    (Cond.lt e f).evalB B σ = some (decide (m < n)) := by
  rw [Cond.evalB, he, Option.bind_some, hf, Option.map_some]
@[simp] theorem size_lit (n : ℕ) : (Expr.lit n).size = 1 := rfl
@[simp] theorem size_var (x : String) : (Expr.var x).size = 1 := rfl
@[simp] theorem size_get (a : String) (i : Expr) : (Expr.get a i).size = i.size + 1 := rfl
@[simp] theorem size_bin (op : Bop) (e f : Expr) :
    (Expr.bin op e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_add (e f : Expr) : (Expr.add e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_sub (e f : Expr) : (Expr.sub e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_mul (e f : Expr) : (Expr.mul e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_div (e f : Expr) : (Expr.div e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_and (e f : Expr) : (Expr.and e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_or (e f : Expr) : (Expr.or e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_xor (e f : Expr) : (Expr.xor e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_shiftl (e f : Expr) : (Expr.shiftl e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_shiftr (e f : Expr) : (Expr.shiftr e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_condEq (e f : Expr) : (Cond.eq e f).size = e.size + f.size + 1 := rfl
@[simp] theorem size_condLt (e f : Expr) : (Cond.lt e f).size = e.size + f.size + 1 := rfl
theorem Run.of_bigStepB {B : ℕ} {c : Com} {σ σ' : Env} {k : ℕ} (h : BigStepB B c σ σ' k) :
    Run B c σ σ' k := ⟨k, le_rfl, h⟩
/-- The plain semantics underneath a `Run`, for the facts that are
about the run and not about the bound. -/
theorem Run.bigStep {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K) :
    ∃ k ≤ K, BigStep c σ σ' k := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk, hbs.bigStep⟩
/-- Slack may be taken at any point in a proof, not only at the end. -/
theorem Run.mono {B : ℕ} {c : Com} {σ σ' : Env} {K K' : ℕ} (h : Run B c σ σ' K) (hK : K ≤ K') :
    Run B c σ σ' K' := by
  obtain ⟨k, hk, hbs⟩ := h; exact ⟨k, hk.trans hK, hbs⟩
theorem Run.skip {B : ℕ} {σ : Env} : Run B .skip σ σ 1 := .of_bigStepB .skip
theorem Run.assign {B : ℕ} {σ : Env} {x : String} {e : Expr} {v : ℕ}
    (h : e.evalB B σ = some v) :
    Run B (.assign x e) σ (σ.setVar x v) (1 + e.size) := .of_bigStepB (.assign h)
theorem Run.store {B : ℕ} {σ : Env} {a : String} {i e : Expr} {idx v : ℕ}
    (hi : i.evalB B σ = some idx) (he : e.evalB B σ = some v)
    (hidx : idx < (σ.arrs a).length) :
    Run B (.store a i e) σ (σ.setArr a idx v) (1 + i.size + e.size) :=
  .of_bigStepB (.store hi he hidx)
theorem Run.seq {B : ℕ} {c d : Com} {σ σ' σ'' : Env} {K K' : ℕ}
    (h : Run B c σ σ' K) (h' : Run B d σ' σ'' K') : Run B (.seq c d) σ σ'' (K + K') := by
  obtain ⟨k, hk, hbs⟩ := h
  obtain ⟨k', hk', hbs'⟩ := h'
  exact ⟨k + k', by omega, .seq hbs hbs'⟩
theorem Run.ite_true {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some true) (h : Run B c σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_true hb hbs⟩
theorem Run.ite_false {B : ℕ} {b : Cond} {c d : Com} {σ σ' : Env} {K : ℕ}
    (hb : b.evalB B σ = some false) (h : Run B d σ σ' K) :
    Run B (.ite b c d) σ σ' (1 + b.size + K) := by
  obtain ⟨k, hk, hbs⟩ := h
  exact ⟨1 + b.size + k, by omega, .ite_false hb hbs⟩
theorem Run.while_false {B : ℕ} {b : Cond} {c : Com} {σ : Env}
    (hb : b.evalB B σ = some false) : Run B (.while b c) σ σ (1 + b.size) :=
  .of_bigStepB (.while_false hb)
end Lax808846Proofs.Reasoning
end

-- BackreferenceMatching.WordRAM.Frame
section
namespace Lax808846Proofs.Imp
end Lax808846Proofs.Imp
namespace Lax808846Proofs.Reasoning
open Lax808846Proofs.Imp
/-- A run leaves every scalar the command cannot assign to alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.vars_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) {y : String} (hy : y ∉ c.wvars) : σ'.vars y = σ.vars y := by
  induction h with
  | skip => rfl
  | assign _ => simp only [Com.wvars, List.mem_singleton] at hy; simp [Env.setVar, hy]
  | store _ _ _ => rfl
  | seq _ _ ih ih' =>
      simp only [Com.wvars, List.mem_append, not_or] at hy
      rw [ih' hy.2, ih hy.1]
  | ite_true _ _ ih => simp only [Com.wvars, List.mem_append, not_or] at hy; exact ih hy.1
  | ite_false _ _ ih => simp only [Com.wvars, List.mem_append, not_or] at hy; exact ih hy.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.wvars] at hy
      rw [ih' (by simpa [Com.wvars] using hy), ih hy]
  | while_false _ => rfl
  | read _ => simp only [Com.wvars, List.mem_singleton] at hy; simp [Env.setVar, hy]
  | write _ => rfl
/-- A run leaves every array the command cannot store into alone. -/
theorem _root_.Lax808846Proofs.Imp.BigStep.arrs_eq {c : Com} {σ σ' : Env} {k : ℕ}
    (h : BigStep c σ σ' k) {a : String} (ha : a ∉ c.warrs) : σ'.arrs a = σ.arrs a := by
  induction h with
  | skip => rfl
  | assign _ => rfl
  | store _ _ _ => simp only [Com.warrs, List.mem_singleton] at ha; simp [Env.setArr, ha]
  | seq _ _ ih ih' =>
      simp only [Com.warrs, List.mem_append, not_or] at ha
      rw [ih' ha.2, ih ha.1]
  | ite_true _ _ ih => simp only [Com.warrs, List.mem_append, not_or] at ha; exact ih ha.1
  | ite_false _ _ ih => simp only [Com.warrs, List.mem_append, not_or] at ha; exact ih ha.2
  | while_true _ _ _ ih ih' =>
      simp only [Com.warrs] at ha
      rw [ih' (by simpa [Com.warrs] using ha), ih ha]
  | while_false _ => rfl
  | read _ => rfl
  | write _ => rfl
/-- **The frame rule for scalars.** A name outside `c.wvars` has the
value it had. On concrete syntax the hypothesis is `by decide`.

The name is explicit: these are used inside `rw` chains, where the
alternative is an `(y := _)` at every step. -/
theorem Run.frame_var {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (y : String) (hy : y ∉ c.wvars) : σ'.vars y = σ.vars y := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.vars_eq hy
/-- **The frame rule for arrays.** -/
theorem Run.frame_arr {B : ℕ} {c : Com} {σ σ' : Env} {K : ℕ} (h : Run B c σ σ' K)
    (a : String) (ha : a ∉ c.warrs) : σ'.arrs a = σ.arrs a := by
  obtain ⟨_, _, hbs⟩ := h.bigStep; exact hbs.arrs_eq ha
end Lax808846Proofs.Reasoning
end

-- BackreferenceMatching.ArrayIteration
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem read_scalar {B : ℕ} {s : Env} {i : String} {v : ℕ} (eq : s.vars i=v) (fit : v < B) :
    (Lax808846Proofs.Imp.Expr.var i).evalB B s=some v := by
  simpa only [eq] using evalB_var (σ := s) (x := i) (by rwa [eq] : s.vars i < B)
theorem advance {B : ℕ} (s : Env) (i : String) (a : ℕ) (value : s.vars i=a) (fit : a+1 < B) :
    Lax808846Proofs.Reasoning.Run B (next i) s (s.setVar i (a+1)) 4 :=
  Lax808846Proofs.Reasoning.Run.assign (evalB_bin (op := .add) (read_scalar value (by omega))
    (evalB_lit (by omega : 1 < B)) fit)
/-- A counted loop costs one comparison and one bounded increment in
addition to the certified body cost. The invariant includes the arrays
being built and any preserved input cells. -/
theorem up_from {B n C : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (small : n < B)
    (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s →
      ∃ z, Lax808846Proofs.Reasoning.Run B body s z C ∧ z.vars idx=k ∧ I (k+1) (z.setVar idx (k+1)))
    (k : ℕ) (hk : k ≤ n) (s : Env) (inv : I k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (up idx lim body) s t ((C+8)*(n-k)+4) ∧ I n t := by
  generalize hd : n-k=d
  induction d generalizing k s with
  | zero =>
    have eq : k=n := by omega
    subst k
    have p := counter n s inv
    have cond := evalB_condLt (read_scalar p.1 small) (read_scalar p.2 small)
    exact ⟨s,Lax808846Proofs.Reasoning.Run.while_false (c := .seq body (next idx)) (by simpa using cond),inv⟩
  | succ d ih =>
    have lt : k < n := by omega
    have p := counter k s inv
    have cond := evalB_condLt (read_scalar p.1 (lt.trans small)) (read_scalar p.2 small)
    have yes : (Cond.lt (.var idx) (.var lim)).evalB B s=some true := by simpa [lt] using cond
    obtain ⟨z,r,pos,step⟩ := item k lt s inv
    have inc := advance (B := B) z idx k pos (by omega)
    obtain ⟨t,tail,last⟩ := ih (k+1) (by omega) (z.setVar idx (k+1)) step (by omega)
    obtain ⟨a,ha,head⟩ := r.seq inc
    obtain ⟨b,hb,rest⟩ := tail
    have all := BigStepB.while_true yes head rest
    refine ⟨t,⟨_,?_,all⟩,last⟩
    change 1+3+a+b ≤ (C+8)*(d+1)+4
    rw [Nat.mul_add]; omega
theorem for_range {B n C : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (small : n < B)
    (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s →
      ∃ z, Lax808846Proofs.Reasoning.Run B body s z C ∧ z.vars idx=k ∧ I (k+1) (z.setVar idx (k+1)))
    (s : Env) (init : I 0 (s.setVar idx 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (forRange idx lim body) s t ((C+8)*n+6) ∧ I n t := by
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := idx) (evalB_lit (σ := s) (by omega : 0 < B))
  obtain ⟨t,r,last⟩ := up_from idx lim body I small counter item 0 (by omega) _ init
  exact ⟨t,(zero.seq r).mono (by change 2+((C+8)*(n-0)+4) ≤ _; rw [Nat.sub_zero]; omega),last⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.BooleanReduction
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem bool_word (b : Bool) {B : ℕ} (one : 1 < B) : b.toNat < B := by cases b <;> simp <;> omega
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.RadixScatter
section
namespace BackreferenceMatching.SubstringIndex
/-- Number of records whose bucket precedes b, and number of earlier
records already written into bucket b at scan position k. -/
def bucketBase {n : ℕ} (key : Fin n → ℕ) (b : ℕ) := (Finset.univ.filter (fun i => key i < b)).card
def bucketUsed {n : ℕ} (key : Fin n → ℕ) (b k : ℕ) :=
  (Finset.univ.filter (fun i => key i=b ∧ i.val < k)).card
def destination {n : ℕ} (key : Fin n → ℕ) (i : Fin n) := bucketBase key (key i)+bucketUsed key (key i) i.val
def tieKey {n : ℕ} (key : Fin n → ℕ) (i : Fin n) := key i*(n+1)+i.val
theorem destination_count {n : ℕ} (key : Fin n → ℕ) (i : Fin n) :
    destination key i+1=ordinal (tieKey key) i := by
  let A := Finset.univ.filter (fun j => key j < key i)
  let B := Finset.univ.filter (fun j => key j=key i ∧ j.val < i.val)
  have union : Finset.univ.filter (fun j => tieKey key j < tieKey key i)=A∪B := by
    apply Finset.ext
    intro j
    have cmp := packed_lt (n+1) (key j) j.val (key i) i.val (by have := j.isLt; omega) (by have := i.isLt; omega)
    constructor
    · intro good
      rcases cmp.mp (Finset.mem_filter.mp good).2 with h|h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · intro good
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,cmp.mpr ?_⟩
      rcases Finset.mem_union.mp good with h|h
      · exact Or.inl (Finset.mem_filter.mp h).2
      · exact Or.inr (Finset.mem_filter.mp h).2
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j ha hb
    have l := (Finset.mem_filter.mp ha).2
    have e := (Finset.mem_filter.mp hb).2.1
    exact (ne_of_lt l) e
  unfold ordinal
  rw [union,Finset.card_union_of_disjoint disj]
  rfl
theorem destination_lt {n : ℕ} (key : Fin n → ℕ) (i j : Fin n) :
    destination key i < destination key j ↔ key i < key j ∨ (key i=key j ∧ i.val < j.val) := by
  rw [←Nat.succ_lt_succ_iff]
  change destination key i+1 < destination key j+1 ↔ _
  rw [destination_count,destination_count,ordinal_lt]
  exact packed_lt (n+1) (key i) i.val (key j) j.val (by have := i.isLt; omega) (by have := j.isLt; omega)
theorem destination_bound {n : ℕ} (key : Fin n → ℕ) (i : Fin n) : destination key i < n := by
  have h := ordinal_bound (tieKey key) i
  rw [←destination_count] at h
  omega
def scatterIndex {n : ℕ} (key : Fin n → ℕ) (i : Fin n) : Fin n := ⟨destination key i,destination_bound key i⟩
theorem scatter_bijective {n : ℕ} (key : Fin n → ℕ) : Function.Bijective (scatterIndex key) := by
  apply Finite.injective_iff_bijective.mp
  intro i j eq
  have same := congrArg Fin.val eq
  change destination key i=destination key j at same
  have neither (a b : Fin n) (h : destination key a=destination key b) :
      ¬(key a < key b ∨ (key a=key b ∧ a.val < b.val)) := fun bad => (ne_of_lt ((destination_lt key a b).mpr bad)) h
  have a := neither i j same
  have b := neither j i same.symm
  apply Fin.ext
  omega
theorem bucket_zero {n : ℕ} (key : Fin n → ℕ) (b : ℕ) : bucketUsed key b 0=0 := by simp [bucketUsed]
theorem bucket_step {n : ℕ} (key : Fin n → ℕ) (b : ℕ) (i : Fin n) :
    bucketUsed key b (i.val+1)=bucketUsed key b i.val+(if key i=b then 1 else 0) := by
  let old := Finset.univ.filter (fun j => key j=b ∧ j.val < i.val)
  let new := Finset.univ.filter (fun j => key j=b ∧ j.val < i.val+1)
  change new.card=old.card+_
  by_cases hit : key i=b
  · have eq : new=insert i old := by
      ext j; simp only [new,old,Finset.mem_insert,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨k,lt⟩
        by_cases e : j=i
        · exact Or.inl e
        · exact Or.inr ⟨k,by have dif : j.val≠i.val := fun x => e (Fin.ext x); omega⟩
      · rintro (rfl|⟨k,h⟩)
        · exact ⟨hit,by omega⟩
        · exact ⟨k,by omega⟩
    simp [eq,old,hit]
  · have eq : new=old := by
      ext j; simp only [new,old,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨k,h⟩
        have ne : j.val≠i.val := fun e => hit ((Fin.ext e : j=i) ▸ k)
        exact ⟨k,by omega⟩
      · rintro ⟨k,h⟩; exact ⟨k,by omega⟩
    simp [eq,hit]
theorem bucket_prefix {n : ℕ} (key : Fin n → ℕ) (b : ℕ) :
    bucketBase key (b+1)=bucketBase key b+bucketUsed key b n := by
  let A := Finset.univ.filter (fun i => key i < b)
  let B := Finset.univ.filter (fun i => key i=b ∧ i.val < n)
  have eq : Finset.univ.filter (fun i => key i < b+1)=A∪B := by
    ext i; simp only [A,B,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and,i.isLt,and_true]; omega
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j a b
    exact (ne_of_lt (Finset.mem_filter.mp a).2) (Finset.mem_filter.mp b).2.1
  unfold bucketBase; rw [eq,Finset.card_union_of_disjoint disj]; rfl
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RadixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem Window.map {s : Env} {key : String} {n : ℕ} {f g : Fin n → ℕ}
    (h : Window s key n f) (eq : ∀ i, f i=g i) : Window s key n g := ⟨h.size,fun i => (h.get i).trans (congrArg some (eq i))⟩
theorem Window.write {s : Env} {key : String} {n : ℕ} {ws : Fin n → ℕ}
    (h : Window s key n ws) (i : Fin n) (v : ℕ) :
    Window (s.setArr key i.val v) key n (Function.update ws i v) := by
  constructor
  · simpa [Env.setArr] using h.size
  · intro j
    have valid := j.isLt.trans_le h.size
    by_cases inj : j=i
    · subst j; simp [Env.setArr,List.getElem?_set,valid]
    · have ne : i.val≠j.val := fun eq => inj (Fin.ext eq.symm)
      simpa [Env.setArr,List.getElem?_set,ne,Ne.symm ne,inj] using h.get j
theorem Window.other {s : Env} {a b : String} {n : ℕ} {ws : Fin n → ℕ} (h : Window s a n ws)
    (i v : ℕ) (ne : a≠b) : Window (s.setArr b i v) a n ws := by
  exact ⟨by simpa [Env.setArr,ne] using h.size,fun j => by simpa [Env.setArr,ne] using h.get j⟩
theorem Window.setVar {s : Env} {a : String} {n : ℕ} {ws : Fin n → ℕ} (h : Window s a n ws)
    (k : String) (v : ℕ) : Window (s.setVar k v) a n ws := ⟨h.size,h.get⟩
theorem used_bound {n : ℕ} (key : Fin n → ℕ) (b i : ℕ) : bucketUsed key b i ≤ n := by
  simpa [bucketUsed] using Finset.card_le_card (Finset.filter_subset (fun j : Fin n => key j=b ∧ j.val < i) Finset.univ)
theorem count_native {B n u : ℕ} (key : Fin n → ℕ) (fit : ∀ i, key i < u) (nf : n < B) (uf : u < B)
    (s : Env) (len : s.vars "length"=n) (data : Window s "tag" n key) (empty : Window s "hist" u (fun _ => 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B countCode s t (16*n+6) ∧
      Window t "hist" u (fun a => bucketUsed key a.val n) := by
  let I (k : ℕ) (z : Env) := z.vars "index"=k ∧ z.vars "length"=n ∧ Window z "tag" n key ∧
    Window z "hist" u (fun a => bucketUsed key a.val k)
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,data.setVar ..,
    (empty.setVar "index" 0).map (fun x => (bucket_zero key x.val).symm)⟩
  have step (k : ℕ) (hk : k < n) (a : Env) (inv : I k a) :
      ∃ z, Lax808846Proofs.Reasoning.Run B countBody a z 8 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,hk⟩
    let b : Fin u := ⟨key i,fit i⟩
    let old := bucketUsed key b.val k
    have now : bucketUsed key b.val (k+1)=old+1 := by simpa [b,old,i] using bucket_step key (key i) i
    have maxVal := used_bound key b.val (k+1)
    have small : old+1 < B := by omega
    have idx := read_scalar inv.1 (hk.trans nf)
    have tag := evalB_get idx (inv.2.2.1.get i) ((fit i).trans uf)
    have hist := evalB_get tag (inv.2.2.2.get b) (show old < B by omega)
    have inc := evalB_bin (op := .add) hist (evalB_lit (by omega : 1 < B)) small
    have run := Lax808846Proofs.Reasoning.Run.store (a := "hist") tag inc (b.isLt.trans_le inv.2.2.2.size)
    let z := a.setArr "hist" b.val (old+1)
    have cells := inv.2.2.2.write b (old+1)
    have equal (j : Fin u) : Function.update (fun a : Fin u => bucketUsed key a.val k) b (old+1) j=bucketUsed key j.val (k+1) := by
      rw [bucket_step key j.val i]
      by_cases same : j=b
      · subst j; simp [b,old,i]
      · have dif : key i≠j.val := fun eq => same (Fin.ext eq.symm)
        simp [same,dif,i]
    exact ⟨z,run,inv.1,by simp [I,z,inv.2.1]; exact ⟨(inv.2.2.1.other b.val (old+1) (by decide)).setVar ..,(cells.map equal).setVar ..⟩⟩
  obtain ⟨t,run,final⟩ := for_range "index" "length" countBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) step s init
  exact ⟨t,run,final.2.2.2⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixOffsets
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem base_bound {n : ℕ} (key : Fin n → ℕ) (b : ℕ) : bucketBase key b ≤ n := by
  simpa [bucketBase] using Finset.card_le_card (Finset.filter_subset (fun i : Fin n => key i < b) Finset.univ)
theorem offsets_native {B n u : ℕ} (key : Fin n → ℕ) (nf : n < B) (uf : u < B)
    (s : Env) (lim : s.vars "radix"=u) (data : Window s "hist" u (fun j => bucketUsed key j.val n)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B offsetsCode s t (18*u+8) ∧
      Window t "hist" u (fun j => bucketBase key j.val) := by
  let values (k : ℕ) (j : Fin u) := if j.val < k then bucketBase key j.val else bucketUsed key j.val n
  let I (k : ℕ) (v : Env) := v.vars "index"=k ∧ v.vars "radix"=u ∧ v.vars "sum"=bucketBase key k ∧
    Window v "hist" u (values k)
  let a := s.setVar "sum" 0
  have start : I 0 (a.setVar "index" 0) := ⟨by simp,by simpa [a] using lim,by simp [a,bucketBase],
    ((data.setVar "sum" 0).setVar "index" 0).map (fun j => by simp [values])⟩
  have item (k : ℕ) (hk : k < u) (v : Env) (inv : I k v) :
      ∃ z, Lax808846Proofs.Reasoning.Run B offsetsBody v z 10 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let j : Fin u := ⟨k,hk⟩
    let old := bucketUsed key k n
    let off := bucketBase key k
    let t := v.setVar "saved" old
    let y := t.setArr "hist" k off
    let z := y.setVar "sum" (off+old)
    have eq : values k j=old := by simp [values,j,old]
    have plus : off+old=bucketBase key (k+1) := (bucket_prefix key k).symm
    have p := read_scalar inv.1 (hk.trans uf)
    have cell := (inv.2.2.2.get j).trans (congrArg some eq)
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "saved") (evalB_get p cell ((used_bound key k n).trans_lt nf))
    have it : t.vars "index"=k := by simpa [t] using inv.1
    have total : t.vars "sum"=off := by simpa [t] using inv.2.2.1
    have offFit := (base_bound key k).trans_lt nf
    have write := Lax808846Proofs.Reasoning.Run.store (a := "hist") (read_scalar it (hk.trans uf)) (read_scalar total offFit)
      (hk.trans_le inv.2.2.2.size)
    have finish := Lax808846Proofs.Reasoning.Run.assign (x := "sum") (evalB_bin (op := .add)
      (read_scalar (show y.vars "sum"=off from total) offFit)
      (read_scalar (show y.vars "saved"=old by simp [y,t]) ((used_bound key k n).trans_lt nf))
      (show off+old < B by rw [plus]; exact (base_bound key (k+1)).trans_lt nf))
    have cells := ((inv.2.2.2.setVar "saved" old).write j off).setVar "sum" (off+old)
    have same (r : Fin u) : Function.update (values k) j off r=values (k+1) r := by
      by_cases eq : r=j
      · subst r; simp [values,j,off]
      · have diff : r.val≠k := fun h => eq (Fin.ext h)
        have test : r.val < k+1 ↔ r.val < k := by omega
        simp [eq,values,test]
    refine ⟨z,first.seq (write.seq finish),by simpa [z,y,t] using inv.1,by simp,?_,by simpa [z] using plus,?_⟩
    · simpa [z,y,t] using inv.2.1
    · exact (cells.map same).setVar ..
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "sum") (evalB_lit (σ := s) (by omega : 0 < B))
  obtain ⟨t,run,last⟩ := for_range "index" "radix" offsetsBody I uf (fun _ _ h => ⟨h.1,h.2.1⟩) item a start
  refine ⟨t,(set.seq run).mono (by change 2+((10+8)*u+6) ≤ 18*u+8; omega),last.2.2.2.map ?_⟩
  intro j; simp [values,j.isLt]
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPlacement
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem Window.copy {s t : Env} {k : String} {n : ℕ} {f : Fin n → ℕ} (w : Window s k n f)
    (same : t.arrs k=s.arrs k) : Window t k n f := ⟨by simpa only [same] using w.size,fun i => by rw [same]; exact w.get i⟩
theorem place_native {B n u : ℕ} (key payload : Fin n → ℕ) (keys : ∀ i, key i < u) (values : ∀ i, payload i < B)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n)
    (tags : Window s "tag" n key) (data : Window s "payload" n payload) (space : n ≤ (s.arrs "sorted").length)
    (offset : Window s "hist" u (fun j => bucketBase key j.val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B placeCode s t (23*n+6) ∧
      ∀ i : Fin n, (t.arrs "sorted")[destination key i]?=some (payload i) := by
  let positions (k : ℕ) (j : Fin u) := bucketBase key j.val+bucketUsed key j.val k
  let I (k : ℕ) (v : Env) := v.vars "index"=k ∧ v.vars "length"=n ∧
    Window v "tag" n key ∧ Window v "payload" n payload ∧ Window v "hist" u (positions k) ∧
    n ≤ (v.arrs "sorted").length ∧ ∀ i : Fin n, i.val < k → (v.arrs "sorted")[destination key i]?=some (payload i)
  have initial : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,tags.setVar ..,data.setVar ..,
    (offset.setVar "index" 0).map (fun i => by simp [positions,bucket_zero]),space,fun _ h => by omega⟩
  have item (k : ℕ) (hk : k < n) (v : Env) (inv : I k v) :
      ∃ z, Lax808846Proofs.Reasoning.Run B placeBody v z 15 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,hk⟩
    let b : Fin u := ⟨key i,keys i⟩
    let pos := destination key i
    let a := v.setVar "bucket" b.val
    let c := a.setVar "cursor" pos
    let d := c.setArr "sorted" pos (payload i)
    let z := d.setArr "hist" b.val (pos+1)
    have pf : pos < n := destination_bound key i
    have kf : b.val < B := b.isLt.trans uf
    have rd := read_scalar inv.1 (hk.trans nf)
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "bucket") (evalB_get rd (inv.2.2.1.get i) kf)
    have akey : a.vars "bucket"=b.val := by simp [a]
    have bval : (a.arrs "hist")[b.val]?=some pos := inv.2.2.2.2.1.get b
    have fetch := Lax808846Proofs.Reasoning.Run.assign (x := "cursor") (evalB_get (read_scalar akey kf) bval (pf.trans nf))
    have pc : c.vars "cursor"=pos := by simp [c]
    have ic : c.vars "index"=k := by simpa [c,a] using inv.1
    have fromTape : (c.arrs "payload")[k]?=some (payload i) := inv.2.2.2.1.get i
    have write := Lax808846Proofs.Reasoning.Run.store (a := "sorted") (read_scalar pc (pf.trans nf))
      (evalB_get (read_scalar ic (hk.trans nf)) fromTape (values i)) (pf.trans_le inv.2.2.2.2.2.1)
    have keyd : d.vars "bucket"=b.val := by simp [d,c,a]
    have add := evalB_bin (op := .add) (read_scalar (show d.vars "cursor"=pos from pc) (pf.trans nf))
      (evalB_lit (by omega : 1 < B)) (show pos+1 < B by omega)
    have inc := Lax808846Proofs.Reasoning.Run.store (a := "hist") (read_scalar keyd kf) add
      (b.isLt.trans_le (show u ≤ (d.arrs "hist").length by simpa [d,c,a] using inv.2.2.2.2.1.size))
    have arrays : Window d "hist" u (positions k) := inv.2.2.2.2.1.copy (by simp [d,c,a])
    have newer (j : Fin u) : Function.update (positions k) b (pos+1) j=positions (k+1) j := by
      unfold positions; rw [bucket_step key j.val i]
      by_cases eq : j=b
      · subst j; simp [b,pos,destination,Nat.add_assoc]
      · have ne : key i≠j.val := fun h => eq (Fin.ext h.symm)
        simp [eq,ne,i]
    have sorted : z.arrs "sorted"=(v.arrs "sorted").set pos (payload i) := by simp [z,d,c,a,Env.setArr]
    have fresh (j : Fin n) (small : j.val < k+1) : (z.arrs "sorted")[destination key j]?=some (payload j) := by
      rw [sorted]
      by_cases eq : i=j
      · subst j
        have valid : pos < (v.arrs "sorted").length := pf.trans_le inv.2.2.2.2.2.1
        exact List.getElem?_set_self valid
      · have neq : pos≠destination key j := fun e => eq ((scatter_bijective key).1 (Fin.ext e))
        have lt : j.val < k := by have ne : j.val≠k := fun e => eq (Fin.ext e.symm); omega
        rw [List.getElem?_set_ne neq]; exact inv.2.2.2.2.2.2 j lt
    refine ⟨z,first.seq (fetch.seq (write.seq inc)),by simpa [z,d,c,a] using inv.1,by simp,?_,?_,?_,?_,?_,fresh⟩
    · simpa [z,d,c,a] using inv.2.1
    · exact inv.2.2.1.copy (by simp [z,d,c,a])
    · exact inv.2.2.2.1.copy (by simp [z,d,c,a])
    · exact ((arrays.write b (pos+1)).map newer).setVar ..
    · simpa [sorted] using inv.2.2.2.2.2.1
  obtain ⟨t,run,final⟩ := for_range "index" "length" placeBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item s initial
  exact ⟨t,run,fun i => final.2.2.2.2.2.2 i i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.ArrayTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
theorem array_length {B K : ℕ} {c : Com} {s t : Env} (run : Lax808846Proofs.Reasoning.Run B c s t K) (a : String) :
    (t.arrs a).length=(s.arrs a).length := by
  obtain ⟨k,cost,big⟩ := run.bigStep
  clear run cost
  induction big with
  | skip | assign | while_false | read | write => rfl
  | store => simp only [Env.setArr]; split <;> simp_all
  | seq _ _ ih jh | while_true _ _ _ ih jh => exact jh.trans ih
  | ite_true _ _ ih | ite_false _ _ ih => exact ih
/-- A tabulation can read every array other than its destination, and every
scalar other than its loop counter. -/
structure Unchanged (src s : Env) (dst : String) : Prop where
  scalar : ∀ x, x≠"index" → s.vars x=src.vars x
  array : ∀ x, x≠dst → s.arrs x=src.arrs x
theorem tabulate_native {B n : ℕ} (dst : String) (addr value : Lax808846Proofs.Imp.Expr) (s : Env)
    (address result : Fin n → ℕ) (length : s.vars "length"=n) (cap : n < B)
    (space : ∀ i, address i < (s.arrs dst).length) (distinct : Function.Injective address)
    (reads : ∀ (i : Fin n) t, t.vars "index"=i.val → Unchanged s t dst →
      addr.evalB B t=some (address i) ∧ value.evalB B t=some (result i)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (tabulate dst addr value) s t ((9+addr.size+value.size)*n+6) ∧
      (∀ i, (t.arrs dst)[address i]?=some (result i)) ∧
      ∀ j, (∀ i, address i≠j) → (t.arrs dst)[j]?=(s.arrs dst)[j]? := by
  let I (k : ℕ) (u : Env) := u.vars "index"=k ∧ Unchanged s u dst ∧ (u.arrs dst).length=(s.arrs dst).length ∧
    (∀ j : Fin n, j.val < k → (u.arrs dst)[address j]?=some (result j)) ∧
    ∀ j, (∀ i : Fin n, i.val < k → address i≠j) → (u.arrs dst)[j]?=(s.arrs dst)[j]?
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,⟨fun x ne => by simp [Env.setVar,ne],fun _ _ => rfl⟩,
    rfl,fun _ lt => by omega,fun _ _ => rfl⟩
  have counters k u (h : I k u) : u.vars "index"=k ∧ u.vars "length"=n :=
    ⟨h.1,(h.2.1.scalar _ (by decide)).trans length⟩
  let body := Com.store dst addr value
  have item k (inside : k < n) u (h : I k u) :
      ∃ z, Lax808846Proofs.Reasoning.Run B body u z (1+addr.size+value.size) ∧
        z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,inside⟩
    let z := u.setArr dst (address i) (result i)
    obtain ⟨ha,hv⟩ := reads i u h.1 h.2.1
    have room : address i < (u.arrs dst).length := by rw [h.2.2.1]; exact space i
    have arr : z.arrs dst=(u.arrs dst).set (address i) (result i) := by simp [z,Env.setArr]
    refine ⟨z,Lax808846Proofs.Reasoning.Run.store ha hv room,h.1,by simp,⟨?_,?_⟩,?_,?_,?_⟩
    · intro x ne; simpa [z,Env.setVar,ne] using h.2.1.scalar x ne
    · intro x ne; simpa [z,Env.setArr,ne] using h.2.1.array x ne
    · change (z.arrs dst).length=_; simpa [arr] using h.2.2.1
    · intro j bound
      change (z.arrs dst)[address j]?=_
      rw [arr]
      by_cases eq : i=j
      · subst j; exact List.getElem?_set_self room
      · rw [List.getElem?_set_ne (fun e => eq (distinct e))]
        exact h.2.2.2.1 j (by have ne : j.val≠k := fun a => eq (Fin.ext a.symm); omega)
    · intro j untouched
      change (z.arrs dst)[j]?=_
      rw [arr,List.getElem?_set_ne (untouched i (by change k < k+1; omega))]
      exact h.2.2.2.2 j (fun i hi => untouched i (by omega))
  obtain ⟨t,run,final⟩ := for_range "index" "length" body I cap counters item s init
  exact ⟨t,run.mono (by rw [show 1+addr.size+value.size+8=9+addr.size+value.size by omega]),fun i => final.2.2.2.1 i i.isLt,fun j h => final.2.2.2.2 j (fun i _ => h i)⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ArrayGather
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
/-- Pointwise evaluation while the destination array is being written. -/
def ReadAt (B : ℕ) (dst : String) (s : Env) {n : ℕ} (e : Lax808846Proofs.Imp.Expr) (f : Fin n → ℕ) :=
  ∀ (i : Fin n) (t : Env), t.vars "index"=i.val → Unchanged s t dst → e.evalB B t=some (f i)
variable {B n : ℕ} {dst : String} {s : Env}
theorem ReadAt.index (h : n < B) : ReadAt B dst s (.var "index") (fun i : Fin n => i.val) :=
  fun i _ iv _ => read_scalar iv (i.isLt.trans h)
theorem ReadAt.scalar (x : String) (a : ℕ) (dif : x≠"index") (eq : s.vars x=a) (fit : a < B) :
    ReadAt B dst s (.var x) (fun _ : Fin n => a) := fun _ _ _ same => read_scalar ((same.scalar x dif).trans eq) fit
theorem ReadAt.lit (x : ℕ) (fit : x < B) : ReadAt B dst s (.lit x) (fun _ : Fin n => x) :=
  fun _ _ _ _ => evalB_lit fit
theorem ReadAt.get {m : ℕ} {x : String} {idx : Fin n → Fin m} {v : Fin m → ℕ}
    {e : Lax808846Proofs.Imp.Expr} (r : ReadAt B dst s e (fun i => (idx i).val))
    (arr : Window s x m v) (dif : x≠dst) (fit : ∀ i, v (idx i) < B) :
    ReadAt B dst s (.get x e) (fun i => v (idx i)) := by
  intro i t pos same
  have entry := arr.get (idx i)
  rw [←same.array x dif] at entry
  exact evalB_get (r i t pos same) entry (fit i)
theorem ReadAt.bin {x y : Fin n → ℕ} {e f : Lax808846Proofs.Imp.Expr}
    (op : Bop) (l : ReadAt B dst s e x) (r : ReadAt B dst s f y) (fit : ∀ i, op.apply (x i) (y i) < B) :
    ReadAt B dst s (.bin op e f) (fun i => op.apply (x i) (y i)) :=
  fun i t p eq => evalB_bin (l i t p eq) (r i t p eq) (fit i)
theorem map_native (dst : String) (v : Fin n → ℕ) (e : Lax808846Proofs.Imp.Expr)
    (len : s.vars "length"=n) (small : n < B) (space : n ≤ (s.arrs dst).length) (read : ReadAt B dst s e v) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (tabulate dst (.var "index") e) s t ((10+e.size)*n+6) ∧ Window t dst n v := by
  obtain ⟨t,run,cells,_⟩ := tabulate_native dst (.var "index") e s Fin.val v len small
    (fun i => i.isLt.trans_le space) Fin.val_injective
    (fun i t p eq => ⟨ReadAt.index small i t p eq,read i t p eq⟩)
  exact ⟨t,run,by rw [array_length run]; exact space,cells⟩
theorem copy_range {srcName dstName : String} {v : Fin n → ℕ} (ne : srcName≠dstName)
    (src : Window s srcName n v) (fit : ∀ i, v i < B) (len : s.vars "length"=n) (small : n < B)
    (space : n ≤ (s.arrs dstName).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (copyRange srcName dstName) s t (12*n+6) ∧ Window t dstName n v :=
  map_native dstName v _ len small space ((ReadAt.index small).get (idx := id) src ne fit)
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.ArrayRows
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
theorem Rows.copy {n rows : ℕ} {s t : Env} {bank : String} {f : ℕ → Fin n → ℕ}
    (p : Rows s bank f rows) (eq : t.arrs bank=s.arrs bank) : Rows t bank f rows := by
  intro k hk i; rw [eq]; exact p k hk i
theorem ReadAt.load {B n : ℕ} {s : Env} {dst src : String} {a v : Fin n → ℕ} {e : Lax808846Proofs.Imp.Expr}
    (read : ReadAt B dst s e a) (dif : src≠dst) (cells : ∀ i, (s.arrs src)[a i]?=some (v i)) (fit : ∀ i, v i < B) :
    ReadAt B dst s (.get src e) v := by
  intro i t pos eq
  exact evalB_get (read i t pos eq) (by rw [eq.array src dif]; exact cells i) (fit i)
theorem copy_row {B n k : ℕ} {s : Env} (src bank : String) (dif : src≠bank) (v : ℕ → Fin n → ℕ)
    (nf : n < B) (len : s.vars "length"=n) (off : s.vars "rowStart"=k*n) (rf : (k+1)*n < B)
    (data : Window s src n (v k)) (words : ∀ i, v k i < B) (prev : Rows s bank v k) (space : (k+1)*n ≤ (s.arrs bank).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (copyRow src bank) s t (14*n+6) ∧ Rows t bank v (k+1) := by
  rw [Nat.succ_mul] at rf space
  have sourceRead := (ReadAt.index (dst := bank) nf).get (idx := id) data dif words
  have base := ReadAt.scalar (B := B) (n := n) (dst := bank) "rowStart" (k*n) (by decide) off (by omega)
  have toAdr := ReadAt.bin .add base (ReadAt.index nf) (fun i => by change k*n+i.val < B; have := i.isLt; omega)
  obtain ⟨t,run,place,frame⟩ := tabulate_native bank _ _ s (fun i : Fin n => k*n+i.val) (v k) len nf
    (fun i => by have := i.isLt; omega) (fun i j h => Fin.ext (Nat.add_left_cancel h))
    (fun i t p same => ⟨toAdr i t p same,sourceRead i t p same⟩)
  refine ⟨t,run,?_⟩
  intro j hj i
  by_cases eq : k=j
  · subst j; exact place i
  · have before : j < k := by omega
    rw [frame]
    · exact prev j before i
    · intro i'
      have stop := Nat.mul_le_mul_right n before
      rw [Nat.succ_mul] at stop
      have room := i.isLt
      omega
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.LogTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- Logarithms for word indices and XOR differences are tabulated once.
A query only reads a cell regardless of the size of its index. -/
theorem logs_native {B n : ℕ} (s : Env) (len : s.vars "logCount"=n) (small : n < B) (two : 2 < B)
    (space : n ≤ (s.arrs "logs").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B logCode s t (20*n+6) ∧ Window t "logs" n (fun i => i.val.log2) := by
  let I k (t : Env) := t.vars "index"=k ∧ t.vars "logCount"=n ∧ n ≤ (t.arrs "logs").length ∧
    ∀ i, i < k → (t.arrs "logs")[i]?=some i.log2
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,space,fun _ h => by omega⟩
  have item k (lt : k < n) t (inv : I k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B logBody t z 12 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    obtain ⟨idx,length,cap,old⟩ := inv
    let z := t.setArr "logs" k k.log2
    have ix := read_scalar idx (lt.trans small)
    have cond := evalB_condLt ix (evalB_lit two)
    have room := lt.trans_le cap
    have run : Lax808846Proofs.Reasoning.Run B logBody t z 12 := by
      by_cases base : k < 2
      · have eq : k.log2=0 := by rw [Nat.log2_def,if_neg (by omega)]
        have write := Lax808846Proofs.Reasoning.Run.store (a := "logs") ix (evalB_lit (by omega : 0 < B)) room
        have res := Lax808846Proofs.Reasoning.Run.ite_true (b := .lt (.var "index") (.lit 2)) (d := Com.store "logs" (.var "index")
          (.add (.get "logs" (.div (.var "index") (.lit 2))) (.lit 1))) (by simpa only [base,decide_true,decide_false] using cond) write
        rw [show z=t.setArr "logs" k 0 by simp [z,eq]]
        exact res.mono (show 1+3+3 ≤ 12 by decide)
      · have earlier := Nat.log2_terminates k (by omega)
        have half := evalB_bin (op := .div) ix (evalB_lit two) (show k/2 < B by omega)
        have retrieve := evalB_get half (old (k/2) earlier) (show (k/2).log2 < B by have := Nat.log2_le_self (k/2); omega)
        have eq : k.log2=(k/2).log2+1 := by rw [Nat.log2_def k,if_pos (by omega)]
        have add := evalB_bin (op := .add) retrieve (evalB_lit (by omega : 1 < B))
          (show (k/2).log2+1 < B by rw [←eq]; exact (Nat.log2_le_self k).trans_lt (lt.trans small))
        have write := Lax808846Proofs.Reasoning.Run.store (a := "logs") ix add room
        have res := Lax808846Proofs.Reasoning.Run.ite_false (b := .lt (.var "index") (.lit 2)) (c := Com.store "logs" (.var "index") (.lit 0))
          (by simpa only [base,decide_true,decide_false] using cond) write
        rw [show z=t.setArr "logs" k ((k/2).log2+1) by simp [z,eq]]
        exact res
    refine ⟨z,run,idx,by simp,by simpa [z] using length,by simpa [z,Env.setArr] using cap,?_⟩
    intro j hj
    change (z.arrs "logs")[j]?=_
    have cells : z.arrs "logs"=(t.arrs "logs").set k k.log2 := by simp [z,Env.setArr]
    rw [cells]
    by_cases equal : k=j
    · subst j; exact List.getElem?_set_self room
    · rw [List.getElem?_set_ne equal]; exact old j (by omega)
  obtain ⟨t,run,all⟩ := for_range "index" "logCount" logBody I small (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run,all.2.2.1,fun i => all.2.2.2 _ i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RangeMatrixIndex
section
namespace BackreferenceMatching.Automata.MatrixRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.RangeProduct
theorem log_capacity_le (n : ℕ) : logCapacity n ≤ 2*(n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    have small : 2^(n+1).log2 ≤ n+1 := Nat.log2_self_le (Nat.succ_ne_zero n)
    change 2^((n+1).log2+1) ≤ 2*((n+1)+1)
    rw [pow_succ]; omega
end BackreferenceMatching.Automata.MatrixRAM
end

-- BackreferenceMatching.MaximalLocalPowers
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
/-- A maximal local power, including its alignment within the text. Maximality
is measured by adding one more full copy at either end. -/
structure LocalPower (w : List α) where
  leftPart : List α
  root : List α
  rightPart : List α
  exponent : ℕ
  primitive : Primitive root
  atLeastTwo : 2 ≤ exponent
  decomposition : w = leftPart ++ copies exponent root ++ rightPart
  leftMax : ¬ ∃ p, leftPart=p++root
  rightMax : ¬ ∃ s, rightPart=root++s
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PrimitiveSquares
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
/-- A larger square beginning at the same position imposes its excess root
length as a period on the smaller root. -/
theorem square_excess_period {u v : List α} (small : u.length ≤ v.length)
    (prefixes : u++u <+: v++v) : u.HasPeriod (v.length-u.length) := by
  have per : (v++v).HasPeriod v.length := by
    simpa [copies_succ] using copies_period v 2
  have h := List.hasPeriod_iff_getElem?.mp (per.infix prefixes.isInfix)
  apply List.hasPeriod_iff_getElem?.mpr
  intro i hi
  have h₁ : i < u.length := by omega
  have h₂ : i < (u++u).length-v.length := by simp only [List.length_append]; omega
  have eq := h i h₂
  rw [List.getElem?_append_left h₁,List.getElem?_append_right (by omega : u.length ≤ i+v.length)] at eq
  simpa only [show i+v.length-u.length=i+(v.length-u.length) by omega] using eq
private theorem prefix_letter {u v : List α} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v[i]? = u[i]? := (List.prefix_iff_getElem?.mp h i hi).trans (List.getElem?_eq_getElem hi).symm
private theorem extend_period {u v : List α} {e g : ℕ} (huv : u <+: v)
    (pe : v.HasPeriod e) (pg : u.HasPeriod g) (he : e ≤ u.length) (ep : 0 < e)
    (gp : 0 < g) (dvd : g∣e) : v.HasPeriod g := by
  apply List.hasPeriod_iff_forall_getElem?_mod.mpr
  intro i hi
  have he' := (Nat.mod_lt i ep).trans_le he
  have hg' := (Nat.mod_lt i gp).trans_le ((Nat.le_of_dvd ep dvd).trans he)
  calc
    v[i]? = v[i%e]? := (pe.getElem?_mod e i v hi).symm
    _ = u[i%e]? := prefix_letter huv he'
    _ = u[i%g]? := by
      rw [←pg.getElem?_mod g (i%e) u he',Nat.mod_mod_of_dvd _ dvd]
    _ = v[i%g]? := (prefix_letter huv hg').symm
/-- Three squares with increasing root lengths and the same starting
position cannot all have their root lengths in a factor-of-two interval
when the shortest root is primitive. -/
theorem three_squares {u v w : List α} (prim : Primitive u)
    (huv : u++u <+: v++v) (hvw : v++v <+: w++w)
    (hm : u.length < v.length) (hl : v.length < w.length) : 2*u.length < w.length := by
  by_contra! short
  let d := v.length-u.length
  let e := w.length-v.length
  let g := d.gcd e
  have hd : 0 < d := by dsimp [d]; omega
  have he : 0 < e := by dsimp [e]; omega
  have lengths : d+e ≤ u.length := by dsimp [d,e]; omega
  have pd : u.HasPeriod d := square_excess_period hm.le huv
  have pe : v.HasPeriod e := square_excess_period hl.le hvw
  have pu : u <+: u++u := ⟨u,rfl⟩
  have pv : v <+: v++v := ⟨v,rfl⟩
  have uv : u <+: v := List.prefix_of_prefix_length_le (pu.trans huv) pv hm.le
  have vu₂ : v <+: u++u := List.prefix_of_prefix_length_le pv huv (by simp only [List.length_append]; omega)
  have pg : u.HasPeriod g := pd.gcd (pe.infix uv.isInfix) (by omega)
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have vg := extend_period uv pe pg (by omega) he gp (Nat.gcd_dvd_right d e)
  have pn : (u++u).HasPeriod u.length := by simpa [copies_succ] using copies_period u 2
  have gd : g ≤ d := Nat.gcd_le_left _ hd
  have size : u.length+g-u.length.gcd g ≤ v.length := by dsimp [d] at gd; omega
  have common := (pn.infix vu₂.isInfix).gcd vg size
  have eq := prim.period_dvd (common.infix uv.isInfix) (Nat.gcd_dvd_left _ _)
  have bound := Nat.gcd_le_right u.length gp
  omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.SquareOccurrences
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
def SquareAt (w : List α) (i p : ℕ) : Prop :=
  ∃ root : List α, root.length = p ∧ Primitive root ∧ root++root <+: w.drop i
theorem SquareAt.length_pos {w : List α} {i p : ℕ} (h : SquareAt w i p) : 0 < p := by
  obtain ⟨u,rfl,hu,_⟩ := h
  exact List.length_pos_iff.mpr hu.1
theorem SquareAt.extent {w : List α} {i p : ℕ} (h : SquareAt w i p) : i+2*p ≤ w.length := by
  obtain ⟨u,rfl,hu,hp⟩ := h
  have k := hp.length_le
  have := List.length_pos_iff.mpr hu.1
  simp only [List.length_append,List.length_drop] at k
  omega
private theorem spaced {w : List α} {i p t r : ℕ} (hp : SquareAt w i p)
    (ht : SquareAt w i t) (hr : SquareAt w i r) (pt : p < t) (tr : t < r) : 2*p < r := by
  obtain ⟨u,rfl,hu,up⟩ := hp
  obtain ⟨v,rfl,_,vp⟩ := ht
  obtain ⟨z,rfl,_,zp⟩ := hr
  apply three_squares hu _ _ pt tr
  · apply List.prefix_of_prefix_length_le up vp
    simp only [List.length_append]; omega
  · apply List.prefix_of_prefix_length_le vp zp
    simp only [List.length_append]; omega
/-- At any starting position a dyadic interval contains at most two
distinct root lengths of primitive squares. -/
theorem square_bucket {w : List α} {i lo : ℕ} (T : Finset ℕ)
    (h : ∀ p∈T, SquareAt w i p ∧ lo ≤ p ∧ p ≤ 2*lo) : T.card ≤ 2 := by
  by_contra! bad
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp bad
  obtain ⟨sa,al,au⟩ := h a ha
  obtain ⟨sb,bl,bu⟩ := h b hb
  obtain ⟨sc,cl,cu⟩ := h c hc
  have f (p t r : ℕ) (sp : SquareAt w i p) (st : SquareAt w i t) (sr : SquareAt w i r)
      (lp : lo ≤ p) (ru : r ≤ 2*lo) : ¬(p < t ∧ t < r) := by
    rintro ⟨lt₁,lt₂⟩
    have := spaced sp st sr lt₁ lt₂
    omega
  have := f a b c sa sb sc al cu
  have := f a c b sa sc sb al bu
  have := f b c a sb sc sa bl au
  have := f b a c sb sa sc bl cu
  have := f c a b sc sa sb cl bu
  have := f c b a sc sb sa cl au
  omega
/-- Primitive square occurrences are identified by their start and the
length of their primitive root. -/
noncomputable def squareLengths (w : List α) (i : ℕ) : Finset ℕ := by
  classical exact (Finset.range (w.length+1)).filter (SquareAt w i)
theorem mem_squareLengths {w : List α} {i p : ℕ} : p∈squareLengths w i ↔ SquareAt w i p := by
  classical
  simp only [squareLengths,Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun h => ⟨by have := h.extent; omega,h⟩⟩
theorem squareLengths_card (w : List α) (i : ℕ) :
    (squareLengths w i).card ≤ 2*(w.length.log2+1) := by
  classical
  let levels := Finset.range (w.length.log2+1)
  have maps : (squareLengths w i : Set ℕ).MapsTo Nat.log2 levels := by
    intro p hp
    have atp := mem_squareLengths.mp hp
    have hlen := atp.extent
    apply Finset.mem_range.mpr
    apply (Nat.log2_lt atp.length_pos.ne').mpr
    exact lt_of_le_of_lt (by omega) (Nat.lt_log2_self (n := w.length))
  rw [Finset.card_eq_sum_card_fiberwise maps]
  calc
    _ ≤ ∑ _ ∈ levels, 2 := by
      apply Finset.sum_le_sum
      intro t _
      apply square_bucket (lo := 2^t)
      intro p hp
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
      have h := mem_squareLengths.mp hm
      have lower := Nat.log2_self_le (n := p) h.length_pos.ne'
      have upper := Nat.lt_log2_self (n := p)
      rw [he] at lower upper
      refine ⟨h,lower,?_⟩
      rw [pow_succ] at upper
      omega
    _ = _ := by simp [levels,Nat.mul_comm]
theorem total_squares (w : List α) :
    (∑ i ∈ Finset.range (w.length+1), (squareLengths w i).card) ≤
      2*(w.length+1)*(w.length.log2+1) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (w.length+1), 2*(w.length.log2+1) :=
      Finset.sum_le_sum (fun i _ => squareLengths_card w i)
    _ = _ := by simp; ring
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.MaximalPowerBudget
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
private theorem left_peeling_unique {root a b : List α} {i j : ℕ}
    (ma : ¬∃ v, a=v++root) (mb : ¬∃ v, b=v++root)
    (eq : a++copies i root = b++copies j root) : a=b ∧ i=j := by
  have strict {x y : List α} {h k : ℕ} (mx : ¬∃ v, x=v++root)
      (same : x++copies h root=y++copies k root) : ¬h < k := by
    intro lt
    let l := k-h-1
    have hk : k=(l+1)+h := by dsimp [l]; omega
    have he : x++copies h root = ((y++copies l root)++root)++copies h root := by
      simpa only [hk,copies_add (l+1) h,copies_add l 1,copies_one,List.append_assoc] using same
    exact mx ⟨_,List.append_cancel_right he⟩
  have hi := strict ma eq
  have hj := strict mb eq.symm
  have e : i=j := by omega
  exact ⟨List.append_cancel_right (e ▸ eq),e⟩
private theorem right_peeling_unique {root a b : List α} {i j : ℕ}
    (ma : ¬∃ v, a=root++v) (mb : ¬∃ v, b=root++v)
    (eq : copies i root++a = copies j root++b) : a=b ∧ i=j := by
  have strict {x y : List α} {h k : ℕ} (mx : ¬∃ v, x=root++v)
      (same : copies h root++x=copies k root++y) : ¬h < k := by
    intro lt
    let l := k-h-1
    have hk : k=h+(l+1) := by dsimp [l]; omega
    have he : copies h root++x=copies h root++(root++(copies l root++y)) := by
      simpa only [hk,copies_add h (l+1),copies_succ,List.append_assoc] using same
    exact mx ⟨_,List.append_cancel_left he⟩
  have hi := strict ma eq
  have hj := strict mb eq.symm
  have e : i=j := by omega
  exact ⟨List.append_cancel_left (e ▸ eq),e⟩
namespace LocalPower
def squareStart {w : List α} (P : LocalPower w) (j : ℕ) := P.leftPart.length+j*P.root.length
private theorem surrounding {w : List α} (P : LocalPower w) (j : ℕ) (hj : j+2 ≤ P.exponent) :
    w=(P.leftPart++copies j P.root)++((P.root++P.root)++(copies (P.exponent-(j+2)) P.root++P.rightPart)) := by
  calc
    w = P.leftPart++copies P.exponent P.root++P.rightPart := P.decomposition
    _ = _ := by
      conv_lhs => rw [show P.exponent=j+(2+(P.exponent-(j+2))) by omega,
        copies_add j (2+_),copies_add 2 _,copies_succ,copies_succ,copies_zero]
      simp [List.append_assoc]
theorem square_parts {w : List α} (P : LocalPower w) (j : ℕ) (hj : j+2 ≤ P.exponent) :
    w.take (P.squareStart j) = P.leftPart++copies j P.root ∧
    w.drop (P.squareStart j) = (P.root++P.root)++(copies (P.exponent-(j+2)) P.root++P.rightPart) := by
  have len : P.squareStart j=(P.leftPart++copies j P.root).length := by simp [squareStart]
  have eq := P.surrounding j hj
  constructor
  · exact (congrArg (List.take (P.squareStart j)) eq).trans (by rw [len,List.take_left])
  · exact (congrArg (List.drop (P.squareStart j)) eq).trans (by rw [len,List.drop_left])
theorem charged_square {w : List α} (P : LocalPower w) (j : ℕ) (hj : j+2 ≤ P.exponent) :
    SquareAt w (P.squareStart j) P.root.length := by
  refine ⟨P.root,rfl,P.primitive,?_⟩
  rw [(P.square_parts j hj).2]
  exact ⟨_,rfl⟩
/-- A primitive square has only one maximal extension at the same alignment.
The charge remembers just its position and root length. -/
theorem charge_injective {w : List α} (P Q : LocalPower w) {i j : ℕ}
    (hi : i+2 ≤ P.exponent) (hj : j+2 ≤ Q.exponent)
    (hs : P.squareStart i=Q.squareStart j) (hl : P.root.length=Q.root.length) :
    P=Q ∧ i=j := by
  obtain ⟨pl,pr⟩ := P.square_parts i hi
  obtain ⟨ql,qr⟩ := Q.square_parts j hj
  rw [hs] at pl pr
  have leq := pl.symm.trans ql
  have req := pr.symm.trans qr
  have r₁ : P.root <+: w.drop (Q.squareStart j) := by rw [pr,List.append_assoc]; exact ⟨_,rfl⟩
  have r₂ : Q.root <+: w.drop (Q.squareStart j) := by rw [qr,List.append_assoc]; exact ⟨_,rfl⟩
  have roots : P.root=Q.root := (List.prefix_iff_eq_take.mp r₁).trans (by
    rw [hl,←List.prefix_iff_eq_take.mp r₂])
  rw [roots] at leq req
  have ml := P.leftMax
  have mr := P.rightMax
  rw [roots] at ml mr
  obtain ⟨left,ij⟩ := left_peeling_unique ml Q.leftMax leq
  obtain ⟨right,rest⟩ := right_peeling_unique mr Q.rightMax (List.append_cancel_left req)
  have exponents : P.exponent=Q.exponent := by omega
  exact ⟨by cases P; cases Q; congr,ij⟩
end LocalPower
/-- The sum of all maximal exponents has the same near-linear bound as the
number of primitive square occurrences. Each power of exponent e charges its
e−1 consecutive squares, and each square is charged at most once. -/
theorem total_exponents {w : List α} (powers : Finset (LocalPower w)) :
    (∑ P ∈ powers, P.exponent) ≤ 4*(w.length+1)*(w.length.log2+1) := by
  classical
  let sources := powers.sigma (fun P => Finset.range (P.exponent-1))
  let targets := (Finset.range (w.length+1)).sigma (squareLengths w)
  let charge (a : Σ _ : LocalPower w, ℕ) : Σ _ : ℕ, ℕ := ⟨a.1.squareStart a.2,a.1.root.length⟩
  have maps : (sources : Set _).MapsTo charge targets := by
    rintro ⟨P,j⟩ hp
    have hj : j < P.exponent-1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have h := P.charged_square j (by omega)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by change P.squareStart j < w.length+1; have := h.extent; omega),mem_squareLengths.mpr h⟩
  have inj : (sources : Set _).InjOn charge := by
    rintro ⟨P,i⟩ hp ⟨Q,j⟩ hq he
    have hi : i < P.exponent-1 := Finset.mem_range.mp (Finset.mem_sigma.mp hp).2
    have hj : j < Q.exponent-1 := Finset.mem_range.mp (Finset.mem_sigma.mp hq).2
    have hpos := congrArg Sigma.fst he
    have hroot := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
    obtain ⟨rfl,rfl⟩ := P.charge_injective Q (i := i) (j := j) (by omega) (by omega) hpos hroot
    rfl
  have hc := Finset.card_le_card_of_injOn charge maps inj
  simp only [sources,targets,Finset.card_sigma,Finset.card_range] at hc
  have cost : (∑ P ∈ powers, P.exponent) ≤ ∑ P ∈ powers, 2*(P.exponent-1) := by
    apply Finset.sum_le_sum
    intro P _
    have := P.atLeastTwo
    omega
  rw [←Finset.mul_sum] at cost
  have bound := hc.trans (total_squares w)
  nlinarith
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodGrid
section
namespace BackreferenceMatching.Repetition
theorem grid_after {i p : ℕ} (hp : 0 < p) :
    p∣gridAfter i p ∧ i ≤ gridAfter i p ∧ gridAfter i p < i+p := by
  have mod := Nat.mod_add_div i p
  have rem := Nat.mod_lt i hp
  by_cases hdiv : i%p=0
  · simp only [gridAfter,hdiv,if_pos]
    refine ⟨dvd_mul_left ..,?_,?_⟩ <;> rw [Nat.mul_comm] <;> omega
  · simp only [gridAfter,hdiv,if_false]
    refine ⟨dvd_mul_left ..,?_,?_⟩ <;> rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (i/p) p] <;> omega
private theorem harmonic_fiber (n : ℕ) (ps : Finset ℕ) (t : ℕ) (positive : ∀ p∈ps, 0 < p) :
    (∑ p ∈ ps.filter (fun p => p.log2=t), n/p) ≤ n := by
  let s := ps.filter (fun p => p.log2=t)
  let d := 2^t
  have dp : 0 < d := by dsimp [d]; positivity
  have inRange {p : ℕ} (hp : p∈s) : d ≤ p ∧ p < d+d := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hp
    have low := Nat.log2_self_le (positive _ hm).ne'
    have high := Nat.lt_log2_self (n := p)
    rw [he] at low high
    exact ⟨low,by simpa [d,pow_succ,Nat.mul_two] using high⟩
  have sub : s ⊆ Finset.Ico d (d+d) := fun _ hm => Finset.mem_Ico.mpr (inRange hm)
  have card : s.card ≤ d := by simpa using Finset.card_le_card sub
  change (∑ p ∈ s, n/p) ≤ n
  calc
    _ ≤ ∑ _ ∈ s, n/d := Finset.sum_le_sum (fun _ hp => Nat.div_le_div_left (inRange hp).1 dp)
    _ = s.card*(n/d) := by simp
    _ ≤ d*(n/d) := Nat.mul_le_mul_right _ card
    _ ≤ n := Nat.mul_div_le ..
/-- The number of grid probes over all positive periods is O(n log n).
This counts even the final boundary check for every period. -/
theorem all_grid_probes (n : ℕ) :
    (∑ p ∈ Finset.Icc 1 n, (n/p+1)) ≤ n*(n.log2+2) := by
  let ps := Finset.Icc 1 n
  let levels := Finset.range (n.log2+1)
  have positive : ∀ p∈ps, 0 < p := fun _ hp => (Finset.mem_Icc.mp hp).1
  have maps (p : ℕ) (hp : p∈ps) : p.log2∈levels := by
    apply Finset.mem_range.mpr
    apply (Nat.log2_lt (positive p hp).ne').mpr
    exact (Finset.mem_Icc.mp hp).2.trans_lt Nat.lt_log2_self
  have total := Finset.sum_fiberwise_of_maps_to maps (fun p => n/p)
  have base : (∑ p∈ps, n/p) ≤ (n.log2+1)*n := by
    rw [←total]
    calc
      _ ≤ ∑ _ ∈ levels, n := Finset.sum_le_sum (fun k _ => harmonic_fiber n ps k positive)
      _ = _ := by simp [levels]
  have card : ps.card=n := by simp [ps]
  change (∑ p∈ps, (n/p+1)) ≤ _
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.mul_one,card]
  nlinarith
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodBands
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
theorem extents_exist (w : List α) (p b : ℕ) : ∃ l r, LeftExtent w p b l ∧ RightExtent w p b r := by
  classical
  have L : ∃ t, t=b ∨ ¬Agrees w p (b-t-1) := ⟨b,Or.inl rfl⟩
  have R : ∃ t, ¬Agrees w p (b+t) := ⟨w.length,fun h => by have := h.1; omega⟩
  let l := Nat.find L
  let r := Nat.find R
  have lb : l ≤ b := Nat.find_min' L (Or.inl rfl)
  refine ⟨l,r,⟨lb,?_,Nat.find_spec L⟩,?_,Nat.find_spec R⟩
  · intro i low high
    have t : b-i-1 < l := by omega
    exact Classical.byContradiction fun bad => Nat.find_min L t (Or.inr (by simpa only [show b-(b-i-1)-1=i by omega] using bad))
  · intro i low high
    have t : i-b < r := by omega
    exact Classical.byContradiction fun bad => Nat.find_min R t (by simpa only [show b+(i-b)=i by omega] using bad)
def bandAt {w : List α} {p b l r : ℕ} (left : LeftExtent w p b l) (right : RightExtent w p b r) :
    AgreementBand w p where
  lo := b-l
  hi := b+r
  order := by omega
  agrees := fun i hlo hhi => by
    by_cases h : i < b
    · exact left.2.1 i hlo h
    · exact right.1 i (by omega) hhi
  leftStop := left.2.2.imp (fun e => by omega) id
  rightStop := right.2
theorem AgreementBand.contains {w : List α} {p : ℕ} (B : AgreementBand w p) {i j b : ℕ}
    (inside : B.lo ≤ b ∧ b < B.hi) (atp : i ≤ b ∧ b < j) (ok : ∀ x, i ≤ x → x < j → Agrees w p x) :
    B.lo ≤ i ∧ j ≤ B.hi := by
  constructor
  · by_contra! bad
    rcases B.leftStop with hz|stop
    · omega
    · exact stop (ok _ (by omega) (by omega))
  · by_contra! bad
    exact B.rightStop (ok _ (by omega) bad)
theorem AgreementBand.unique {w : List α} {p : ℕ} (A B : AgreementBand w p) {b : ℕ}
    (ha : A.lo ≤ b ∧ b < A.hi) (hb : B.lo ≤ b ∧ b < B.hi) : A.lo=B.lo ∧ A.hi=B.hi := by
  have h := A.contains ha hb B.agrees
  have j := B.contains hb ha A.agrees
  omega
/-- Every run of at least p comparisons is seen at one canonical grid point.
The same two extension queries at that point recover its exact boundaries. -/
theorem canonical_probe {w : List α} {p i j : ℕ} (hp : 0 < p) (size : i+p ≤ j)
    (ok : ∀ x, i ≤ x → x < j → Agrees w p x) :
    ∃ (A : AgreementBand w p) (b : ℕ), p∣b ∧ A.lo ≤ i ∧ j ≤ A.hi ∧
      b=gridAfter A.lo p ∧ A.lo ≤ b ∧ b < A.hi ∧
      ∀ l r (hl : LeftExtent w p b l) (hr : RightExtent w p b r),
        (bandAt hl hr).lo=A.lo ∧ (bandAt hl hr).hi=A.hi := by
  obtain ⟨l,r,hl,hr⟩ := extents_exist w p i
  let A := bandAt hl hr
  have a : A.lo ≤ i := by change i-l ≤ i; omega
  have t := ok i (by omega) (by omega)
  have pos : 0 < r := by
    by_contra! h
    have fail := hr.2
    apply fail; rwa [show i+r=i by omega]
  have ai : A.lo ≤ i ∧ i < A.hi := ⟨a,by change i < i+r; omega⟩
  obtain ⟨low,high⟩ := A.contains ai (show i ≤ i ∧ i < j by omega) ok
  obtain ⟨div,start,last⟩ := grid_after (i := A.lo) hp
  let b := gridAfter A.lo p
  have inBand : A.lo ≤ b ∧ b < A.hi := ⟨start,by change gridAfter A.lo p < _ ; omega⟩
  refine ⟨A,b,div,low,high,rfl,inBand.1,inBand.2,?_⟩
  intro u v left right
  have seen := A.agrees b inBand.1 inBand.2
  have rv : 0 < v := by by_contra! z; have stop := right.2; exact stop (by rwa [show b+v=b by omega])
  apply AgreementBand.unique (bandAt left right) A (b := b) _ inBand
  change b-u ≤ b ∧ b < b+v
  omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodBandPowers
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
namespace LocalPower
theorem word_bounds {w : List α} (P : LocalPower w) :
    P.leftPart.length+P.exponent*P.root.length+P.rightPart.length=w.length := by
  have e := congrArg List.length P.decomposition
  simpa only [List.length_append,copies_length] using e.symm
theorem middle_slice {w : List α} (P : LocalPower w) (i j : ℕ) (fits : i+j ≤ P.exponent) :
    BackreferenceMatching.SubstringIndex.slice w (P.leftPart.length+i*P.root.length) (j*P.root.length)=copies j P.root := by
  let k := P.exponent-(i+j)
  have eq : P.exponent=i+(j+k) := by dsimp [k]; omega
  have whole : w=(P.leftPart++copies i P.root)++(copies j P.root++(copies k P.root++P.rightPart)) := by
    simpa only [eq,copies_add,List.append_assoc] using P.decomposition
  refine (congrArg (fun text => BackreferenceMatching.SubstringIndex.slice text (P.leftPart.length+i*P.root.length) (j*P.root.length)) whole).trans ?_
  rw [BackreferenceMatching.SubstringIndex.slice,←copies_length i P.root,←List.length_append,List.drop_left,←copies_length j P.root,List.take_left]
theorem periodic_chars {w : List α} (P : LocalPower w) :
    let a := P.leftPart.length
    let p := P.root.length
    ∀ x, a ≤ x → x < a+(P.exponent-1)*p → Agrees w p x := by
  intro a p
  have ex := P.atLeastTwo
  let j := P.exponent-1
  have total : P.exponent=j+1 := by dsimp [j]; omega
  have fit := P.word_bounds
  rw [total,Nat.succ_mul] at fit
  apply (shift_slices w a (j*p) p (by change a+j*p+p ≤ w.length; dsimp [a,p]; omega)).mp
  have left := P.middle_slice 0 j (by omega)
  have right := P.middle_slice 1 j (by omega)
  simpa only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] using left.trans (by simpa only [Nat.zero_mul,Nat.add_zero,Nat.one_mul] using right.symm)
theorem root_at {w : List α} (P : LocalPower w) (i : ℕ) (hi : i < P.exponent) :
    BackreferenceMatching.SubstringIndex.slice w (P.leftPart.length+i*P.root.length) P.root.length=P.root := by
  simpa only [Nat.one_mul,copies_one] using P.middle_slice i 1 (by omega)
theorem aligned_window {w : List α} (P : LocalPower w) (A : AgreementBand w P.root.length)
    (start : A.lo ≤ P.leftPart.length) (finish : P.leftPart.length+(P.exponent-1)*P.root.length ≤ A.hi) :
    P.leftPart.length < A.lo+P.root.length ∧ A.hi < P.leftPart.length+P.exponent*P.root.length := by
  let a := P.leftPart.length
  let p := P.root.length
  let j := P.exponent-1
  have pp : 0 < p := List.length_pos_iff.mpr P.primitive.1
  have ex := P.atLeastTwo
  have ej : P.exponent=j+1 := by dsimp [j]; omega
  have ep : P.exponent*p=j*p+p := by rw [ej,Nat.succ_mul]
  have fit : a+P.exponent*p+P.rightPart.length=w.length := P.word_bounds
  have jp : p ≤ j*p := by
    have jj : 1 ≤ j := by dsimp [j]; omega
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p jj
  change A.lo ≤ a at start
  change a+j*p ≤ A.hi at finish
  change a < A.lo+p ∧ A.hi < a+P.exponent*p
  constructor
  · by_contra! neg
    have pa : p ≤ a := by omega
    have eq := (shift_slices w (a-p) p p (by omega)).mpr
      (fun x h₁ h₂ => A.agrees x (by omega) (by omega))
    rw [show a-p+p=a by omega] at eq
    have root : BackreferenceMatching.SubstringIndex.slice w a p=P.root := by simpa only [Nat.zero_mul,Nat.add_zero] using P.root_at 0 (by omega)
    have cut : w.take a=P.leftPart := by
      refine (congrArg (List.take a) P.decomposition).trans ?_
      simp [a,List.append_assoc]
    have head : BackreferenceMatching.SubstringIndex.slice w (a-p) p=P.root := eq.trans root
    apply P.leftMax
    refine ⟨w.take (a-p),?_⟩
    rw [←cut,←head,BackreferenceMatching.SubstringIndex.slice,←List.take_add,show a-p+p=a by omega]
  · by_contra! neg
    have off : a+j*p+p ≤ A.hi := by omega
    have last := A.agrees (a+j*p+p-1) (by omega) (by omega)
    have bound := last.1
    change a+j*p+p-1+p < w.length at bound
    have eq := (shift_slices w (a+j*p) p p (by omega)).mpr
      (fun x h₁ h₂ => A.agrees x (by omega) (by omega))
    have root : BackreferenceMatching.SubstringIndex.slice w (a+j*p) p=P.root := P.root_at j (by omega)
    have suffix : w.drop (a+P.exponent*p)=P.rightPart := by
      refine (congrArg (List.drop (a+P.exponent*p)) P.decomposition).trans ?_
      change (P.leftPart++copies P.exponent P.root++P.rightPart).drop
        (P.leftPart.length+P.exponent*P.root.length)=P.rightPart
      rw [←copies_length,←List.length_append,List.drop_left]
    have rightPos : a+j*p+p=a+P.exponent*p := by omega
    rw [rightPos,root,BackreferenceMatching.SubstringIndex.slice,suffix] at eq
    exact P.rightMax ⟨P.rightPart.drop p,by rw [eq,List.take_append_drop]⟩
end LocalPower
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PeriodEnumeration
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
def bandExponent {w : List α} {p : ℕ} (A : AgreementBand w p) (i : ℕ) := (A.hi-i)/p+1
theorem exponent_eq {i j p e : ℕ} (hp : 0 < p) (he : 0 < e)
    (lo : i+(e-1)*p ≤ j) (hi : j < i+e*p) : (j-i)/p+1=e := by
  have first : e-1 ≤ (j-i)/p := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have last : (j-i)/p < e := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  omega
/-- The generated start offsets, the root length, and the computed exponent
recover every maximal aligned power, including ones touching the text ends. -/
theorem LocalPower.generated {w : List α} (P : LocalPower w) :
    let p := P.root.length
    let i := P.leftPart.length
    ∃ (A : AgreementBand w p) (b : ℕ), p∣b ∧ b=gridAfter A.lo p ∧ b < A.hi ∧
      A.lo ≤ i ∧ i < A.lo+p ∧ i+p ≤ A.hi ∧ bandExponent A i=P.exponent ∧ BackreferenceMatching.SubstringIndex.slice w i p=P.root := by
  intro p i
  have hp : 0 < p := List.length_pos_iff.mpr P.primitive.1
  have he := P.atLeastTwo
  have lp : p ≤ (P.exponent-1)*p := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right p (show 1 ≤ P.exponent-1 by omega)
  obtain ⟨A,b,hb,low,high,canonical,_,inside,_⟩ := canonical_probe (i := i) (j := i+(P.exponent-1)*p) hp
    (by omega) P.periodic_chars
  obtain ⟨left,right⟩ := P.aligned_window A low high
  exact ⟨A,b,hb,canonical,inside,low,left,by omega,exponent_eq hp (by omega) high right,
    by simpa only [Nat.zero_mul,Nat.add_zero] using P.root_at 0 (by omega)⟩
theorem band_power {w : List α} {p i : ℕ} (A : AgreementBand w p) (hp : 0 < p)
    (low : A.lo ≤ i) (left : i < A.lo+p) (square : i+p ≤ A.hi) (prim : Primitive (BackreferenceMatching.SubstringIndex.slice w i p)) :
    ∃ P : LocalPower w, P.leftPart=w.take i ∧ P.root=BackreferenceMatching.SubstringIndex.slice w i p ∧
      P.exponent=bandExponent A i ∧ P.rightPart=w.drop (i+P.exponent*p) := by
  let d := (A.hi-i)/p
  let root := BackreferenceMatching.SubstringIndex.slice w i p
  have prod : d*p ≤ A.hi-i := Nat.div_mul_le_self .. 
  have maxProd : A.hi-i < (d+1)*p := by
    have m := Nat.mod_add_div (A.hi-i) p
    have mr := Nat.mod_lt (A.hi-i) hp
    rw [Nat.mul_comm p] at m
    change A.hi-i < ((A.hi-i)/p+1)*p; rw [Nat.add_mul,Nat.one_mul]; omega
  have dp : 1 ≤ d := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have hd : i+d*p ≤ A.hi := by omega
  have upper : A.hi < i+(d+1)*p := by omega
  have hiPos : 0 < A.hi := by omega
  have endCell := (A.agrees (A.hi-1) (by omega) (by omega)).1
  have bound : A.hi+p ≤ w.length := by omega
  have fits : i+(d+1)*p ≤ w.length := by rw [Nat.add_mul,Nat.one_mul]; omega
  have rl : root.length=p := by simp [root,BackreferenceMatching.SubstringIndex.slice]; omega
  have run := (shift_slices w i (d*p) p (by omega)).mpr (fun x a b => A.agrees x (by omega) (by omega))
  have power := take_power (s := w.drop i) d p (by simpa [BackreferenceMatching.SubstringIndex.slice,List.drop_drop] using run)
  change (w.drop i).take ((d+1)*p)=copies (d+1) root at power
  have eq : w=w.take i++copies (d+1) root++w.drop (i+(d+1)*p) := by
    rw [←power,←List.drop_drop,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have leftMax : ¬∃ u, w.take i=u++root := by
    rintro ⟨u,e⟩
    have len := congrArg List.length e
    simp only [List.length_take,List.length_append,rl,Nat.min_eq_left (by omega : i ≤ w.length)] at len
    have before : BackreferenceMatching.SubstringIndex.slice w (i-p) p=root := by
      have which := congrArg (List.drop (i-p)) e
      rw [show i-p=u.length by omega,List.drop_left] at which
      simpa only [BackreferenceMatching.SubstringIndex.slice,show i-p=u.length by omega,List.drop_take,show i-u.length=p by omega] using which
    have cells := (shift_slices w (i-p) p p (by omega)).mp (by rwa [show i-p+p=i by omega])
    rcases A.leftStop with zero|stop
    · omega
    · by_cases z : A.lo=0
      · omega
      · exact stop (cells (A.lo-1) (by omega) (by omega))
  have rightMax : ¬∃ v, w.drop (i+(d+1)*p)=root++v := by
    rintro ⟨v,e⟩
    have remain := congrArg List.length e
    simp only [List.length_drop,List.length_append,rl] at remain
    have endRoot : BackreferenceMatching.SubstringIndex.slice w (i+(d+1)*p) p=root := by rw [BackreferenceMatching.SubstringIndex.slice,e,←rl,List.take_left]
    have prev : BackreferenceMatching.SubstringIndex.slice w (i+d*p) p=root := by
      rw [eq,BackreferenceMatching.SubstringIndex.slice,show d*p=(copies d root).length by rw [copies_length,rl]]
      have l : (w.take i).length=i := by simp; omega
      rw [copies_add d 1 root,copies_one,
        show i+(copies d root).length=((w.take i)++copies d root).length by simp [l],
        ←List.append_assoc,List.append_assoc (w.take i++copies d root),List.drop_left,←rl,List.take_left]
    have add : i+d*p+p=i+(d+1)*p := by rw [Nat.add_mul,Nat.one_mul]; omega
    have cells := (shift_slices w (i+d*p) p p (by omega)).mp (by rw [add,prev,endRoot])
    exact A.rightStop (cells A.hi hd (by omega))
  exact ⟨⟨w.take i,root,w.drop (i+(d+1)*p),d+1,prim,by omega,eq,leftMax,rightMax⟩,rfl,rfl,rfl,rfl⟩
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.BandRotations
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
theorem Primitive.rotate {u : List α} (h : Primitive u) (k : ℕ) : Primitive (u.rotate k) := by
  have up := List.length_pos_iff.mpr h.1
  let z : Fin (u.rotate k).length := ⟨0,by simpa using up⟩
  apply (primitive_iff_unique_rotation z).mpr
  intro j eq
  have jl : j.val < u.length := by simpa using j.isLt
  let j' : Fin u.length := ⟨j.val,jl⟩
  let z' : Fin u.length := ⟨0,up⟩
  have same : (u.rotate j.val).rotate k=u.rotate k := by
    simpa only [List.rotate_rotate,Nat.add_comm j.val k,z,List.rotate_zero,Nat.add_zero] using eq
  have uq := h.rotation_injective (a₁ := j') (a₂ := z') (by simpa [j',z'] using (List.rotate_eq_rotate.mp same))
  have v : j'.val=z'.val := congrArg (fun i : Fin u.length => i.val) uq
  exact Fin.ext v
theorem primitive_rotate {u : List α} (k : ℕ) : Primitive (u.rotate k) ↔ Primitive u := by
  refine ⟨?_,fun h => h.rotate k⟩
  intro h
  have nz : u≠[] := fun e => h.1 (by simp [e])
  have pos := List.length_pos_iff.mpr nz
  let r := k%u.length
  have hr : r < u.length := Nat.mod_lt _ pos
  have same : u.rotate r=u.rotate k := List.rotate_mod .. 
  rw [←same] at h
  have p := h.rotate (u.length-r)
  simpa only [List.rotate_rotate,show r+(u.length-r)=u.length by omega,List.rotate_length] using p
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.PowerProbes
section
namespace BackreferenceMatching.Repetition
open SubstringIndex (slice)
variable {α : Type}
def LocalPower.record {w : List α} (P : LocalPower w) : PowerRecord := ⟨P.leftPart.length,P.root.length,P.exponent⟩
theorem mem_alignments (lo hi p i : ℕ) (wide : lo+p ≤ hi) :
    i∈alignments lo hi p ↔ lo ≤ i ∧ i < lo+p ∧ i+p ≤ hi := by
  simp only [alignments,List.mem_map,List.mem_range,lt_min_iff]
  constructor
  · rintro ⟨a,⟨h,k⟩,rfl⟩; omega
  · rintro ⟨h,k,l⟩; exact ⟨i-lo,⟨by omega,by omega⟩,by omega⟩
private theorem band_space {w : List α} {p : ℕ} (A : AgreementBand w p) (hp : 0 < p) (wide : A.lo+p ≤ A.hi) :
    A.hi+p ≤ w.length := by
  have b := (A.agrees (A.hi-1) (by omega) (by omega)).1
  omega
theorem probe_sound {w : List α} (D : PowerIndex w) (p b : ℕ) (hp : 0 < p) (rec : PowerRecord)
    (h : rec∈probeRecords D p b) : ∃ P : LocalPower w, P.record=rec := by
  dsimp only [probeRecords] at h
  split at h
  · rename_i good
    obtain ⟨fit,_,wide,prim⟩ := good
    let A := bandAt (D.left_ok p b fit) (D.right_ok p b fit)
    change A.lo+p ≤ A.hi at wide
    change D.isPrimitive A.lo p=true at prim
    obtain ⟨i,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨low,left,square⟩ := (mem_alignments A.lo A.hi p i wide).mp mem
    have endOK := band_space A hp wide
    have first := (D.primitive_ok p A hp wide).mp prim
    have rot := band_rotations A hp wide (i-A.lo) (by omega)
    rw [show A.lo+(i-A.lo)=i by omega] at rot
    have here : Primitive (BackreferenceMatching.SubstringIndex.slice w i p) := by rw [rot]; exact first.rotate (i-A.lo)
    obtain ⟨P,loc,root,exp,_⟩ := band_power A hp low left square here
    refine ⟨P,?_⟩
    unfold LocalPower.record
    rw [loc,root,exp]
    have pos : (w.take i).length=i := by simp; omega
    have width : (BackreferenceMatching.SubstringIndex.slice w i p).length=p := by simp [BackreferenceMatching.SubstringIndex.slice]; omega
    rw [pos,width]; rfl
  · simp at h
theorem all_records {w : List α} (D : PowerIndex w) (rec : PowerRecord) :
    rec∈records D ↔ ∃ P : LocalPower w, P.record=rec := by
  constructor
  · intro h
    obtain ⟨u,_,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨z,_,hh⟩ := List.mem_flatMap.mp hit
    exact probe_sound D (u+1) _ (by omega) rec hh
  · rintro ⟨P,rfl⟩
    let i := P.leftPart.length
    let p := P.root.length
    have hp : 0 < p := List.length_pos_iff.mpr P.primitive.1
    obtain ⟨A,b,div,canon,inside,low,left,square,exp,root⟩ := P.generated
    have wide : A.lo+p ≤ A.hi := by omega
    have space := band_space A hp wide
    have fit : b+p ≤ w.length := by omega
    let E := bandAt (D.left_ok p b fit) (D.right_ok p b fit)
    have start := (grid_after (i := A.lo) hp).2.1
    have ab : A.lo ≤ b ∧ b < A.hi := ⟨by rwa [canon],inside⟩
    have nzd : 0 < D.right p b := by
      by_contra! z
      have fail := (D.right_ok p b fit).2
      exact fail (by simpa only [show b+D.right p b=b by omega] using A.agrees b ab.1 ab.2)
    have eb : E.lo ≤ b ∧ b < E.hi := by change b-D.left p b ≤ b ∧ b < b+D.right p b; omega
    obtain ⟨sameL,sameR⟩ := E.unique A eb ab
    have firstP : Primitive (BackreferenceMatching.SubstringIndex.slice w A.lo p) := by
      have rot := band_rotations A hp wide (i-A.lo) (by omega)
      rw [show A.lo+(i-A.lo)=i by omega,root] at rot
      exact (primitive_rotate (i-A.lo)).mp (rot ▸ P.primitive)
    have bool := (D.primitive_ok p A hp wide).mpr firstP
    have found : P.record∈probeRecords D p b := by
      change b-D.left p b=A.lo at sameL
      change b+D.right p b=A.hi at sameR
      have take : b+p ≤ w.length ∧ b=gridAfter A.lo p ∧ A.lo+p ≤ A.hi ∧ D.isPrimitive A.lo p=true := ⟨fit,canon,wide,bool⟩
      simp only [probeRecords,sameL,sameR,if_pos take]
      refine List.mem_map.mpr ⟨i,(mem_alignments A.lo A.hi p i wide).mpr ⟨low,left,square⟩,?_⟩
      exact congrArg (PowerRecord.mk i p) exp
    have m : b/p*p=b := Nat.div_mul_cancel div
    have count : b/p < w.length/p+1 := by have small := Nat.div_le_div_right (show b ≤ w.length by omega) (c := p); omega
    apply List.mem_flatMap.mpr
    refine ⟨p-1,List.mem_range.mpr (by omega),?_⟩
    simp only [show p-1+1=p by omega]
    exact List.mem_flatMap.mpr ⟨b/p,List.mem_range.mpr count,by rw [m]; exact found⟩
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.MatchContext
section
namespace BackreferenceMatching.Repetition.IndexRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM
def preserves (c : Com) (regs banks : List String) : Bool :=
  regs.all (fun name => decide (name∉c.wvars)) && banks.all (fun name => decide (name∉c.warrs))
theorem preserve_vars {B K : ℕ} {c : Com} {s t : Env} {regs banks : List String}
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (test : preserves c regs banks=true) :
    ∀ x∈regs,t.vars x=s.vars x := by
  rw [preserves,Bool.and_eq_true] at test
  exact fun x hx => run.frame_var _ (of_decide_eq_true (List.all_eq_true.mp test.1 x hx))
theorem preserve_arrays {B K : ℕ} {c : Com} {s t : Env} {regs banks : List String}
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (test : preserves c regs banks=true) :
    ∀ x∈banks,t.arrs x=s.arrs x := by
  rw [preserves,Bool.and_eq_true] at test
  exact fun x hx => run.frame_arr _ (of_decide_eq_true (List.all_eq_true.mp test.2 x hx))
end BackreferenceMatching.Repetition.IndexRAM
end

-- BackreferenceMatching.WeightedIteration
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
/-- A counted loop can charge each iteration its own proved bound. The
machine increments its counter once and reevaluates the guard once per item. -/
theorem weighted_from {B n : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (cost : ℕ → ℕ)
    (small : n < B) (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s → ∃ t, Lax808846Proofs.Reasoning.Run B body s t (cost k) ∧
      t.vars idx=k ∧ I (k+1) (t.setVar idx (k+1)))
    (k : ℕ) (fit : k ≤ n) (s : Env) (h : I k s) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (up idx lim body) s t
      ((∑ j ∈ Finset.Ico k n, (cost j+8))+4) ∧ I n t := by
  generalize length : n-k=d
  induction d generalizing k s with
  | zero =>
    have eq : k=n := by omega
    subst k
    obtain ⟨i,l⟩ := counter n s h
    have stop := evalB_condLt (read_scalar i small) (read_scalar l small)
    refine ⟨s,?_,h⟩
    simpa only [up,Finset.Ico_self,Finset.sum_empty,Nat.zero_add,Cond.size,Lax808846Proofs.Imp.Expr.size] using
      (Lax808846Proofs.Reasoning.Run.while_false (c := .seq body (next idx)) (stop.trans (congrArg some (by simp))))
  | succ d ih =>
    have lt : k < n := by omega
    obtain ⟨v,head,ix,step⟩ := item k lt s h
    have plus := advance (B := B) v idx k ix (by omega)
    obtain ⟨t,tail,last⟩ := ih (k+1) (by omega) (v.setVar idx (k+1)) step (by omega)
    obtain ⟨now,bound⟩ := counter k s h
    have cond := evalB_condLt (read_scalar now (lt.trans small)) (read_scalar bound small)
    have yes : (Cond.lt (.var idx) (.var lim)).evalB B s=some true := by simpa [lt] using cond
    obtain ⟨h₁,b₁,first⟩ := head.seq plus
    obtain ⟨h₂,b₂,rest⟩ := tail
    have finished := BigStepB.while_true yes first rest
    refine ⟨t,⟨_,?_,finished⟩,last⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot lt]
    change 1+3+h₁+h₂ ≤ _
    omega
theorem weighted_range {B n : ℕ} (idx lim : String) (body : Com) (I : ℕ → Env → Prop) (cost : ℕ → ℕ)
    (small : n < B) (counter : ∀ k s, I k s → s.vars idx=k ∧ s.vars lim=n)
    (item : ∀ k, k < n → ∀ s, I k s → ∃ t, Lax808846Proofs.Reasoning.Run B body s t (cost k) ∧
      t.vars idx=k ∧ I (k+1) (t.setVar idx (k+1))) (s : Env) (init : I 0 (s.setVar idx 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (forRange idx lim body) s t
      ((∑ j ∈ Finset.range n, (cost j+8))+6) ∧ I n t := by
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := idx) (evalB_lit (σ := s) (show 0 < B by omega))
  obtain ⟨t,run,last⟩ := weighted_from idx lim body I cost small counter item 0 (by omega) _ init
  have eq : Finset.Ico 0 n=Finset.range n := by ext j; simp
  exact ⟨t,(zero.seq run).mono (by rw [eq]; change 2+(_+4) ≤ _; omega),last⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.MinRows
section
namespace BackreferenceMatching.SubstringIndex
theorem padded_level_out {n : ℕ} (v : Fin n → ℕ) (k i : ℕ) (past : n ≤ i) :
    minLevel (padded v) k i=0 := by
  induction k generalizing i with
  | zero => simp [minLevel,padded,show ¬i < n by omega]
  | succ k ih => simp [minLevel,ih i past]
theorem padded_level_clamp {n : ℕ} (v : Fin n → ℕ) (k i : ℕ) :
    minLevel (padded v) k (min i n)=minLevel (padded v) k i := by
  by_cases small : i ≤ n
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega),padded_level_out _ _ _ (le_refl _),padded_level_out _ _ _ (by omega)]
theorem min_level_bound {n B : ℕ} (v : Fin n → ℕ) (pos : 0 < B) (fits : ∀ i, v i < B) (k i : ℕ) :
    minLevel (padded v) k i < B := by
  induction k generalizing i with
  | zero => unfold minLevel padded; split <;> solve | apply fits | exact pos
  | succ k ih => exact (min_le_left _ _).trans_lt (ih i)
theorem padded_query {n : ℕ} (v : ℕ → ℕ) {a b : ℕ} (nonempty : a < b) (inside : b ≤ n) :
    intervalMin (padded (fun i : Fin n => v i.val)) a b=intervalMin v a b := by
  let f := padded (fun i : Fin n => v i.val)
  have same (t : ℕ) : t ≤ intervalMin f a b ↔ t ≤ intervalMin v a b := by
    rw [interval_min_spec _ nonempty,interval_min_spec _ nonempty]
    have eq (i : ℕ) (j : i < b) : f i=v i := by simp [f,padded,j.trans_le inside]
    exact ⟨fun h i l r => by rw [←eq i r]; exact h i l r,fun h i l r => by rw [eq i r]; exact h i l r⟩
  exact le_antisymm ((same _).mp (le_refl _)) ((same _).mpr (le_refl _))
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.MinRowMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem minimum_row {B n : ℕ} (v : Fin n → ℕ) (bank : String) (ne : bank≠"minScratch") (k : ℕ) (s : Env)
    (len : s.vars "length"=n+1) (last : s.vars "lastPos"=n) (off : s.vars "rowStart"=k*(n+1)) (span : s.vars "span"=2^k)
    (nf : n+1 < B) (stride : n+2^k < B) (capacity : (k+1)*(n+1) < B) (fit : ∀ i, v i < B)
    (data : Rows s bank (fun a (i : Fin (n+1)) => minLevel (padded v) a i.val) (k+1))
    (room : n+1 ≤ (s.arrs "minScratch").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (computeMinRow bank) s t (30*(n+1)+6) ∧
      Window t "minScratch" (n+1) (fun i => minLevel (padded v) (k+1) i.val) := by
  let dest := "minScratch"
  let g := minLevel (padded v) k
  let pos := fun (i : Fin (n+1)) => (⟨min (i.val+2^k) n,by omega⟩ : Fin (n+1))
  have valBound (i : ℕ) : g i < B := min_level_bound v (by omega) fit k i
  rw [Nat.succ_mul] at capacity
  have idx := ReadAt.index (dst := dest) (s := s) nf
  have lastReg := ReadAt.scalar (B := B) (n := n+1) (dst := dest) "lastPos" n (by decide) last (by omega)
  have spanReg := ReadAt.scalar (B := B) (n := n+1) (dst := dest) "span" (2^k) (by decide) span (by omega)
  have base := ReadAt.scalar (B := B) (n := n+1) (dst := dest) "rowStart" (k*(n+1)) (by decide) off (by omega)
  have sum := ReadAt.bin .add idx spanReg (fun i => by change i.val+2^k < B; have := i.isLt; omega)
  have gap := ReadAt.bin .sub lastReg sum (fun i => by change n-(i.val+2^k) < B; omega)
  have clip := ReadAt.bin .sub lastReg gap (fun i => by change n-(n-(i.val+2^k)) < B; omega)
  have clipped : ReadAt B dest s rightCell (fun i => (pos i).val) := by
    intro i t p same
    exact (clip i t p same).trans (congrArg some (by change n-(n-(i.val+2^k))=min (i.val+2^k) n; omega))
  have leftAddr := ReadAt.bin .add base idx (fun i => by change k*(n+1)+i.val < B; have := i.isLt; omega)
  have rightAddr := ReadAt.bin .add base clipped (fun i => by change k*(n+1)+(pos i).val < B; have := (pos i).isLt; omega)
  have left := leftAddr.load ne (data k (by omega)) (fun i => valBound i.val)
  have right := rightAddr.load ne (fun i => data k (by omega) (pos i)) (fun i => valBound (pos i).val)
  have minus := ReadAt.bin .sub left right (fun i => by change g i.val-g (pos i).val < B; have := valBound i.val; omega)
  have lesser := ReadAt.bin .sub left minus (fun i => by change g i.val-(g i.val-g (pos i).val) < B; have := valBound i.val; omega)
  have read : ReadAt B dest s (smaller (rowCell bank (.var "index")) (rowCell bank rightCell))
      (fun i : Fin (n+1) => minLevel (padded v) (k+1) i.val) := by
    intro i t p same
    apply (lesser i t p same).trans
    apply congrArg some
    change g i.val-(g i.val-g (min (i.val+2^k) n))=min (g i.val) (g (i.val+2^k))
    rw [show g (min (i.val+2^k) n)=g (i.val+2^k) from padded_level_clamp v k (i.val+2^k)]
    omega
  exact map_native _ _ _ len nf room read
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.MinQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem minimum_query {B n R : ℕ} (v : ℕ → ℕ) (bank : String) (a b : ℕ) (ab : a < b) (fit : b ≤ n)
    (s : Env) (lo : s.vars "low"=a) (hi : s.vars "end"=b) (step : s.vars "stride"=n+1)
    (values : ∀ i, i < n → v i < B) (nf : n+1 < B) (rf : R < B) (bankFit : R*(n+1) < B)
    (kf : (b-a).log2 < R) (logEntry : (s.arrs "logs")[b-a]?=some (b-a).log2)
    (power : Window s "powers" R (fun t => 2^t.val))
    (archive : Rows s bank (fun k (i : Fin (n+1)) => minLevel (padded (fun j : Fin n => v j.val)) k i.val) R) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (selectMin bank) s t 30 ∧ t.vars "minimum"=intervalMin v a b := by
  let k := (b-a).log2
  let d := 2^k
  let g := minLevel (padded (fun j : Fin n => v j.val)) k
  have ds : d ≤ b-a := Nat.log2_self_le (by omega)
  have dpos : 0 < d := by dsimp [d]; positivity
  have lowBound (i : ℕ) : g i < B := min_level_bound _ (by omega) (fun j => values j.val j.isLt) k i
  have rk : k < R := kf
  have level := Lax808846Proofs.Reasoning.Run.assign (x := "rmqLevel") (evalB_get
    (evalB_bin (op := .sub) (read_scalar hi (by omega)) (read_scalar lo (by omega)) (show b-a < B by omega))
    logEntry (rk.trans rf))
  let t₁ := s.setVar "rmqLevel" k
  have k₁ : t₁.vars "rmqLevel"=k := by simp [t₁]
  have pow := Lax808846Proofs.Reasoning.Run.assign (x := "rmqWidth") (evalB_get (read_scalar k₁ (rk.trans rf))
    (show (t₁.arrs "powers")[k]?=some d from power.get ⟨k,rk⟩) (by omega))
  let t₂ := t₁.setVar "rmqWidth" d
  have room := (Nat.mul_le_mul_right (n+1) rk).trans_lt bankFit
  rw [Nat.succ_mul] at room
  have mul := Lax808846Proofs.Reasoning.Run.assign (x := "rmqBase") (evalB_bin (op := .mul)
    (read_scalar (show t₂.vars "rmqLevel"=k by simp [t₂,t₁]) (rk.trans rf))
    (read_scalar (show t₂.vars "stride"=n+1 by simpa [t₂,t₁] using step) nf) (show k*(n+1) < B by omega))
  let t₃ := t₂.setVar "rmqBase" (k*(n+1))
  have base₃ : t₃.vars "rmqBase"=k*(n+1) := by simp [t₃]
  have addr₁ := evalB_bin (op := .add) (read_scalar base₃ (by omega))
    (read_scalar (show t₃.vars "low"=a by simpa [t₃,t₂,t₁] using lo) (by omega)) (show k*(n+1)+a < B by omega)
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "leftVal")
    (evalB_get addr₁ (show (t₃.arrs bank)[k*(n+1)+a]?=some (g a) from archive k rk ⟨a,by omega⟩) (lowBound _))
  let t₄ := t₃.setVar "leftVal" (g a)
  have minus := evalB_bin (op := .sub)
    (read_scalar (show t₄.vars "end"=b by simpa [t₄,t₃,t₂,t₁] using hi) (by omega))
    (read_scalar (show t₄.vars "rmqWidth"=d by simp [t₄,t₃,t₂]) (by omega)) (show b-d < B by omega)
  have addr₂ := evalB_bin (op := .add) (read_scalar (show t₄.vars "rmqBase"=k*(n+1) by simp [t₄,t₃]) (by omega))
    minus (show k*(n+1)+(b-d) < B by omega)
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "rightVal") (evalB_get addr₂
    (show (t₄.arrs bank)[k*(n+1)+(b-d)]?=some (g (b-d)) from archive k rk ⟨b-d,by omega⟩) (lowBound _))
  let t₅ := t₄.setVar "rightVal" (g (b-d))
  have x := read_scalar (show t₅.vars "leftVal"=g a by simp [t₅,t₄]) (lowBound _)
  have y := read_scalar (show t₅.vars "rightVal"=g (b-d) by simp [t₅]) (lowBound _)
  have sub := evalB_bin (op := .sub) x y (show g a-g (b-d) < B by have := lowBound a; omega)
  have out := Lax808846Proofs.Reasoning.Run.assign (x := "minimum") (evalB_bin (op := .sub) x sub
    (show g a-(g a-g (b-d)) < B by have := lowBound a; omega))
  refine ⟨_,level.seq (pow.seq (mul.seq (first.seq (second.seq out)))),?_⟩
  change (t₅.setVar "minimum" (g a-(g a-g (b-d)))).vars "minimum"=_
  change g a-(g a-g (b-d))=intervalMin v a b
  rw [←padded_query v (n := n) ab fit]
  change g a-(g a-g (b-d))=min (g a) (g (b-d))
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixQueryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
structure QuerySpace (B n : ℕ) (s : Env) : Prop where
  length : s.vars "length"=n
  stride : s.vars "stride"=n+1
  logs : Window s "logs" (n+1) (fun i => i.val.log2)
  powers : Window s "powers" (n.log2+1) (fun i => 2^i.val)
  fits : n+1 < B
  levels : n.log2+1 < B
  rows : (n.log2+1)*(n+1) < B
theorem QuerySpace.copy {B n : ℕ} {s t : Env} (p : QuerySpace B n s) (l : t.vars "length"=s.vars "length")
    (stride : t.vars "stride"=s.vars "stride") (logs : t.arrs "logs"=s.arrs "logs") (pow : t.arrs "powers"=s.arrs "powers") :
    QuerySpace B n t := ⟨l.trans p.length,stride.trans p.stride,p.logs.copy logs,p.powers.copy pow,p.fits,p.levels,p.rows⟩
theorem SuffixTables.copy {q : ℕ} {s t : Env} {w : List (Fin q)} {names : SuffixNames}
    (p : SuffixTables s w names) (eq : ∀ k, t.arrs k=s.arrs k) : SuffixTables t w names :=
  ⟨p.rank.copy (eq _),p.order.copy (eq _),p.heightMin.copy (eq _),p.rankMin.copy (eq _)⟩
private theorem read_pair {q B : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (i j : ℕ)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (nf : w.length+1 < B)
    (iv : s.vars "queryI"=i) (jv : s.vars "queryJ"=j) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (fetchPair names.ranks) s t 6 ∧
      t.vars "rankA"=rankOfStart w i ∧ t.vars "rankB"=rankOfStart w j := by
  have lf := (rank_fits w i).trans_lt (show w.length < B by omega)
  have rf := (rank_fits w j).trans_lt (show w.length < B by omega)
  have left := Lax808846Proofs.Reasoning.Run.assign (x := "rankA") (evalB_get (read_scalar iv (by omega))
    (tables.rank.get ⟨i,by omega⟩) lf)
  let a := s.setVar "rankA" (rankOfStart w i)
  have right := Lax808846Proofs.Reasoning.Run.assign (x := "rankB")
    (evalB_get (read_scalar (show a.vars "queryJ"=j by simpa [a] using jv) (by omega))
      (show (a.arrs names.ranks)[j]?=some (rankOfStart w j) from tables.rank.get ⟨j,by omega⟩) rf)
  exact ⟨_,left.seq right,by simp [a],by simp⟩
private theorem ordered_endpoints {B x y : ℕ} (s : Env) (a : s.vars "rankA"=x) (b : s.vars "rankB"=y)
    (xf : x < B) (yf : y < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B endpoints s t 12 ∧ t.vars "low"=min x y ∧ t.vars "end"=max x y := by
  have u := read_scalar a xf
  have v := read_scalar b yf
  have sub := evalB_bin (op := .sub) u v (show x-y < B by omega)
  have low := Lax808846Proofs.Reasoning.Run.assign (x := "low")
    (evalB_bin (op := .sub) u sub (show x-(x-y) < B by omega))
  let t := s.setVar "low" (x-(x-y))
  have u' := read_scalar (show t.vars "rankA"=x by simpa [t] using a) xf
  have v' := read_scalar (show t.vars "rankB"=y by simpa [t] using b) yf
  have gap := evalB_bin (op := .sub) v' u' (show y-x < B by omega)
  have high := Lax808846Proofs.Reasoning.Run.assign (x := "end")
    (evalB_bin (op := .add) u' gap (show x+(y-x) < B by omega))
  exact ⟨_,low.seq high,by simp [t]; omega,by simp; omega⟩
theorem lce_native {B q : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (i j : ℕ)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (iv : s.vars "queryI"=i) (jv : s.vars "queryJ"=j)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (lceLookup names) s t 52 ∧ t.vars "minimum"=rankLCE w i j := by
  let a := rankOfStart w i
  let b := rankOfStart w j
  have bound := space.fits
  have af := rank_fits w i
  have bf := rank_fits w j
  obtain ⟨u,pair,ra,rb⟩ := read_pair w s names i j hi hj bound iv jv tables
  have cond := evalB_condEq (read_scalar (B := B) ra (by omega)) (read_scalar rb (by omega))
  let test := Cond.eq (.var "rankA") (.var "rankB")
  change test.evalB B u=some (a==b) at cond
  by_cases equal : a=b
  · have length := (pair.frame_var "length" (by change "length"∉(fetchPair "x").wvars; decide)).trans space.length
    have idx := (pair.frame_var "queryI" (by change "queryI"∉(fetchPair "x").wvars; decide)).trans iv
    have sub := Lax808846Proofs.Reasoning.Run.assign (x := "minimum") (evalB_bin (op := .sub)
      (read_scalar length (by omega)) (read_scalar idx (by omega)) (show w.length-i < B by omega))
    have run := Lax808846Proofs.Reasoning.Run.ite_true (b := test) (d := .seq endpoints (selectMin names.heights))
      (cond.trans (congrArg some (by simp [equal]))) sub
    refine ⟨_,(pair.seq run).mono (by decide),?_⟩
    change (u.setVar "minimum" (w.length-i)).vars "minimum"=(if a=b then _ else _)
    simp [equal]
  · have lt : min a b < max a b := by omega
    have within : max a b ≤ w.length := by change max (rankOfStart w i) (rankOfStart w j) ≤ _; omega
    obtain ⟨v,ends,l,h⟩ := ordered_endpoints (B := B) u ra rb (af.trans_lt (by omega)) (bf.trans_lt (by omega))
    have before := pair.seq ends
    have stride := (before.frame_var "stride" (by change "stride"∉(Com.seq (fetchPair "x") endpoints).wvars; decide)).trans space.stride
    let lo := min a b
    let top := max a b
    have range : top-lo ≤ w.length := by dsimp [top,lo]; omega
    have logSmall : (top-lo).log2 < w.length.log2+1 := by
      apply (Nat.log2_lt (by dsimp [top,lo]; omega : top-lo≠0)).mpr
      exact range.trans_lt Nat.lt_log2_self
    have useLog : (v.arrs "logs")[top-lo]?=some (top-lo).log2 := by
      rw [before.frame_arr "logs" (by change "logs"∉([] : List String); decide)]
      exact space.logs.get ⟨_,by omega⟩
    have memory := tables.heightMin.copy (before.frame_arr names.heights (by change _∉([] : List String); simp))
    obtain ⟨t,minimum,out⟩ := minimum_query (heightAt w) names.heights lo top lt within v l h stride
      (fun x _ => by have sz := ((heights_ok w x _).mp (le_refl _)).1; omega) bound space.levels space.rows logSmall useLog
      (space.powers.copy (before.frame_arr _ (by change "powers"∉([] : List String); decide))) memory
    have answer := Lax808846Proofs.Reasoning.Run.ite_false (b := test) (c := .assign "minimum" (.sub (.var "length") (.var "queryI")))
      (cond.trans (congrArg some (by simp [equal]))) (ends.seq minimum)
    refine ⟨t,pair.seq answer,?_⟩
    change t.vars "minimum"=(if a=b then _ else intervalMin _ lo top)
    rwa [if_neg equal]
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankRangeMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def rangeOrTop (v : ℕ → ℕ) (a b top : ℕ) := if a < b then intervalMin v a b else top
theorem outside_best (v : ℕ → ℕ) (n a b best : ℕ) (valid : ∀ i, i < n → v i ≤ n) (bounds : b ≤ n)
    (more : a+1 < b) (low : a ≤ best) (high : best < b) :
    min (rangeOrTop v a best (n+1)) (rangeOrTop v (best+1) b (n+1))=runnerValue v a best b := by
  have small {i j : ℕ} (lt : i < j) (endOK : j ≤ n) : intervalMin v i j ≤ n := by
    obtain ⟨t,_,ht,eq⟩ := range_attained v i j lt
    rw [←eq]; exact valid t (ht.trans_le endOK)
  by_cases fst : a=best
  · have lt : best+1 < b := by omega
    rw [runnerValue,if_pos fst,rangeOrTop,if_neg (by omega),rangeOrTop,if_pos lt,Nat.min_eq_right]
    exact (small lt bounds).trans (Nat.le_succ _)
  · have left : a < best := by omega
    rw [runnerValue,if_neg fst,rangeOrTop,if_pos left]
    by_cases last : best+1=b
    · rw [if_pos last,rangeOrTop,if_neg (by omega),Nat.min_eq_left]
      exact (small left (by omega)).trans (Nat.le_succ _)
    · rw [if_neg last,rangeOrTop,if_pos (by omega)]
theorem optional_rank_min {q B : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (a b : ℕ)
    (left : a ≤ w.length) (right : b ≤ w.length) (lo : s.vars "low"=a) (hi : s.vars "end"=b)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (optionalMin names.minimumRanks) s t 34 ∧
      t.vars "minimum"=rangeOrTop (rankOfStart w) a b (w.length+1) := by
  have nf := space.fits
  have test := evalB_condLt (read_scalar (B := B) lo (by omega)) (read_scalar hi (by omega))
  by_cases yes : a < b
  · have period : b-a ≤ w.length := by omega
    have logSmall : (b-a).log2 < w.length.log2+1 :=
      (Nat.log2_lt (show b-a≠0 by omega)).mpr (period.trans_lt Nat.lt_log2_self)
    have log : (s.arrs "logs")[b-a]?=some (b-a).log2 := space.logs.get ⟨_,by omega⟩
    obtain ⟨t,run,ans⟩ := minimum_query (rankOfStart w) names.minimumRanks a b yes right s lo hi space.stride
      (fun i _ => (rank_fits w i).trans_lt (by omega)) nf space.levels space.rows logSmall log space.powers tables.rankMin
    exact ⟨t,Lax808846Proofs.Reasoning.Run.ite_true (d := .assign "minimum" (.var "stride"))
      (test.trans (congrArg some (by simp [yes]))) run,by simpa [rangeOrTop,yes] using ans⟩
  · have op := Lax808846Proofs.Reasoning.Run.assign (x := "minimum") (read_scalar space.stride nf)
    have run := Lax808846Proofs.Reasoning.Run.ite_false (c := selectMin names.minimumRanks)
      (test.trans (congrArg some (by simp [yes]))) op
    exact ⟨_,run.mono (by decide),by simp [rangeOrTop,yes]⟩
/-- Frame rules for scalar-only suffix queries. -/
theorem keep_tables {B K q : ℕ} {s t : Env} {c : Com} {names : SuffixNames} {w : List (Fin q)}
    (p : SuffixTables s w names) (run : Lax808846Proofs.Reasoning.Run B c s t K) (clean : c.warrs=[]) :
    SuffixTables t w names := p.copy (fun k => run.frame_arr k (by simp [clean]))
theorem keep_space {B K n : ℕ} {s t : Env} {c : Com} (p : QuerySpace B n s)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (clean : c.warrs=[])
    (len : "length"∉c.wvars) (width : "stride"∉c.wvars) : QuerySpace B n t :=
  p.copy (run.frame_var _ len) (run.frame_var _ width) (run.frame_arr _ (by simp [clean])) (run.frame_arr _ (by simp [clean]))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankPairLookup
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem request_native {q B : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames)
    (x y : String) (dif : y≠"low") (a b : ℕ) (left : a ≤ w.length) (right : b ≤ w.length)
    (lo : s.vars x=a) (hi : s.vars y=b) (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (requestMin names x y) s t 38 ∧
      t.vars "minimum"=rangeOrTop (rankOfStart w) a b (w.length+1) := by
  have nf := space.fits
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "low") (read_scalar (B := B) lo (by omega))
  let u := s.setVar "low" a
  have last : u.vars y=b := by simpa [u,Env.setVar,dif] using hi
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "end") (read_scalar (B := B) last (by omega))
  let v := u.setVar "end" b
  have prep := first.seq second
  have sp := keep_space space prep rfl (by change "length"∉["low","end"]; decide) (by change "stride"∉["low","end"]; decide)
  obtain ⟨t,run,ans⟩ := optional_rank_min w v names a b left right (by simp [v,u]) (by simp [v]) sp (keep_tables tables prep rfl)
  exact ⟨t,first.seq (second.seq run),ans⟩
theorem first_native {B q : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (a b : ℕ)
    (low : s.vars "rangeA"=a) (hi : s.vars "rangeB"=b) (nonempty : a < b) (fit : b ≤ w.length)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    let r := intervalMin (rankOfStart w) a b
    let best := startAt w r
    ∃ t, Lax808846Proofs.Reasoning.Run B (pickFirst names) s t 45 ∧
      t.vars "best"=best ∧ t.vars "afterBest"=best+1 ∧ a ≤ best ∧ best < b := by
  intro r best
  have nf := space.fits
  obtain ⟨u,req,ans⟩ := request_native w s names _ _ (by decide) a b (by omega) fit low hi space tables
  have minRank : u.vars "minimum"=r := by simpa only [rangeOrTop,if_pos nonempty,r] using ans
  obtain ⟨j,lo,lt,eq⟩ := range_attained (rankOfStart w) a b nonempty
  have same : best=j := by change startAt w (intervalMin _ _ _)=j; rw [←eq]; exact start_rank w (le_trans lt.le fit)
  have rf : r ≤ w.length := by change intervalMin _ _ _ ≤ _; rw [←eq]; exact rank_fits w j
  have ord := tables.order.copy (req.frame_arr names.starts (by change _∉([] : List String); simp))
  have cell : (u.arrs names.starts)[r]?=some best := ord.get ⟨r,by omega⟩
  have pick := Lax808846Proofs.Reasoning.Run.assign (x := "best") (evalB_get (read_scalar (B := B) minRank (by omega)) cell (by omega))
  let v := u.setVar "best" best
  have nxt := Lax808846Proofs.Reasoning.Run.assign (x := "afterBest") (evalB_bin (op := .add)
    (read_scalar (show v.vars "best"=best by simp [v]) (show best < B by omega)) (evalB_lit (show 1 < B by omega)) (show best+1 < B by omega))
  exact ⟨_,req.seq (pick.seq nxt),by simp [v],by simp,by omega,by omega⟩
private theorem clipped_min (x y : ℕ) : x-(x-y)=min y x := by omega
theorem second_native {B q : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (a b best : ℕ)
    (left : s.vars "rangeA"=a) (right : s.vars "rangeB"=b) (pos : s.vars "best"=best)
    (after : s.vars "afterBest"=best+1) (more : a+1 < b) (lo : a ≤ best) (hi : best < b) (fit : b ≤ w.length)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    let r := runnerValue (rankOfStart w) a best b
    ∃ t, Lax808846Proofs.Reasoning.Run B (pickSecond names) s t 85 ∧ t.vars "runner"=startAt w r := by
  intro r
  let f := rankOfStart w
  let sentinel := w.length+1
  let l := rangeOrTop f a best sentinel
  let h := rangeOrTop f (best+1) b sentinel
  have nf := space.fits
  have fits (x y : ℕ) (bound : y ≤ w.length) : rangeOrTop f x y sentinel < B := by
    unfold rangeOrTop; split
    · rename_i nonempty; obtain ⟨j,_,_,eq⟩ := range_attained f x y nonempty; rw [←eq]; exact (rank_fits _ _).trans_lt (by omega)
    · exact nf
  obtain ⟨u,req₁,ans⟩ := request_native w s names _ _ (by decide) a best (by omega) (by omega) left pos space tables
  have store := Lax808846Proofs.Reasoning.Run.assign (x := "leftMin") (read_scalar ans (fits a best (by omega)))
  let v := u.setVar "leftMin" l
  have prev := req₁.seq store
  let canonical := Com.seq (requestMin ⟨"","","",""⟩ "rangeA" "best") (.assign "leftMin" (.var "minimum"))
  have frame (x : String) (ok : x∉canonical.wvars) : v.vars x=s.vars x := prev.frame_var x ok
  have sp := keep_space space prev rfl (show "length"∉canonical.wvars by decide) (show "stride"∉canonical.wvars by decide)
  obtain ⟨z,req₂,ar⟩ := request_native w v names _ _ (by decide) (best+1) b (by omega) fit
    ((frame "afterBest" (by decide)).trans after) ((frame "rangeB" (by decide)).trans right) sp (keep_tables tables prev rfl)
  have leftVal : z.vars "leftMin"=l := (req₂.frame_var "leftMin" (by change "leftMin"∉(requestMin ⟨"","","",""⟩ "" "").wvars; decide)).trans (by simp [v])
  have a₁ := read_scalar leftVal (fits a best (by omega))
  have a₂ := read_scalar (show z.vars "minimum"=h from ar) (fits (best+1) b fit)
  have gap := evalB_bin (op := .sub) a₂ a₁ (show h-l < B by have := fits (best+1) b fit; change h < B at this; omega)
  have address := evalB_bin (op := .sub) a₂ gap (show h-(h-l) < B by have := fits (best+1) b fit; change h < B at this; omega)
  have id : h-(h-l)=r := by
    have min := outside_best f w.length a b best (fun j _ => rank_fits w j) fit more lo hi
    change Nat.min l h=r at min
    exact (clipped_min h l).trans min
  obtain ⟨j,_,_,_,eq⟩ := runner_attained f a best b more lo hi
  have inside : r ≤ w.length := by change runnerValue f a best b ≤ _; rw [←eq]; exact rank_fits _ _
  have ord := tables.order.copy ((prev.seq req₂).frame_arr names.starts (by change _∉([] : List String); simp))
  have slot : (z.arrs names.starts)[h-(h-l)]?=some (startAt w r) := by rw [id]; exact ord.get ⟨r,by omega⟩
  have run := Lax808846Proofs.Reasoning.Run.assign (x := "runner") (evalB_get address slot ((start_fits w r).trans_lt (by omega)))
  exact ⟨_,req₁.seq (store.seq (req₂.seq run)),by simp⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.BandTestMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem certified_pair {q B : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (a p : ℕ)
    (more : 1 < p) (fit : a+p ≤ w.length) (rv : s.vars "rangeA"=a) (per : s.vars "period"=p)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    let best := startAt w (intervalMin (rankOfStart w) a (a+p))
    let runner := startAt w (runnerValue (rankOfStart w) a best (a+p))
    ∃ t, Lax808846Proofs.Reasoning.Run B (twoRanks names) s t 134 ∧ t.vars "best"=best ∧ t.vars "runner"=runner := by
  intro best runner
  have nf := space.fits
  have setEnd := Lax808846Proofs.Reasoning.Run.assign (x := "rangeB") (evalB_bin (op := .add)
    (read_scalar rv (show a < B by omega)) (read_scalar per (show p < B by omega)) (show a+p < B by omega))
  let v := s.setVar "rangeB" (a+p)
  have vspace := keep_space space setEnd rfl (by decide) (by decide)
  obtain ⟨d,first,bestAt,next,lo,hi⟩ := first_native w v names a (a+p) (by simpa [v] using rv) (by simp [v])
    (by omega) fit vspace (keep_tables tables setEnd rfl)
  let dummy : SuffixNames := ⟨"","","",""⟩
  have frame (x : String) (h : x∉(pickFirst dummy).wvars) := first.frame_var x (show x∉(pickFirst names).wvars from h)
  have sp := keep_space vspace first rfl (show "length"∉(pickFirst dummy).wvars by decide) (show "stride"∉(pickFirst dummy).wvars by decide)
  have ar : d.vars "rangeA"=a := (frame _ (by decide)).trans (by simpa [v] using rv)
  have br : d.vars "rangeB"=a+p := (frame _ (by decide)).trans (by simp [v])
  obtain ⟨t,second,chosen⟩ := second_native w d names a (a+p) best ar br bestAt next (by omega) lo hi fit sp
    (keep_tables (keep_tables tables setEnd rfl) first rfl)
  exact ⟨t,setEnd.seq (first.seq second),(second.frame_var _ (by change "best"∉(pickSecond dummy).wvars; decide)).trans bestAt,chosen⟩
private theorem compare_rotations {B t p : ℕ} (s : Env) (cur : s.vars "minimum"=t) (exp : s.vars "period"=p)
    (tf : t < B) (pf : p < B) (one : 1 < B) : ∃ z, Lax808846Proofs.Reasoning.Run B compareRotations s z 6 ∧
      z.vars "primitive"=(if t < p then 1 else 0) := by
  have cmp := evalB_condLt (read_scalar cur tf) (read_scalar exp pf)
  by_cases test : t < p
  · have op := Lax808846Proofs.Reasoning.Run.assign (x := "primitive") (evalB_lit (σ := s) one)
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_true (d := .assign "primitive" (.lit 0))
      (cmp.trans (congrArg some (by simp [test]))) op,by simp [test]⟩
  · have op := Lax808846Proofs.Reasoning.Run.assign (x := "primitive") (evalB_lit (σ := s) (show 0 < B by omega))
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "primitive" (.lit 1))
      (cmp.trans (congrArg some (by simp [test]))) op,by simp [test]⟩
theorem band_test_native {B q : ℕ} (w : List (Fin q)) (s : Env) (names : SuffixNames) (a p : ℕ)
    (first : s.vars "rangeA"=a) (period : s.vars "period"=p) (fit : a+p ≤ w.length) (two : 2 < B)
    (space : QuerySpace B w.length s) (tables : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (bandTest names) s t 200 ∧
      t.vars "primitive"=(Repetition.bandPrimitive w a p).toNat := by
  let dummy : SuffixNames := ⟨"","","",""⟩
  have nf := space.fits
  have cond := evalB_condLt (read_scalar (B := B) period (by omega)) (evalB_lit two)
  by_cases single : p ≤ 1
  · have branch := Lax808846Proofs.Reasoning.Run.assign (x := "primitive") (evalB_lit (σ := s) (show 1 < B by omega))
    have op := Lax808846Proofs.Reasoning.Run.ite_true (d := .seq (twoRanks names) (.seq (pairQuery names) compareRotations))
      (cond.trans (congrArg some (by simp [show p < 2 by omega]))) branch
    exact ⟨_,op.mono (by decide),by simp [Repetition.bandPrimitive,single]⟩
  · let best := startAt w (intervalMin (rankOfStart w) a (a+p))
    let j := startAt w (runnerValue (rankOfStart w) a best (a+p))
    have ib : best ≤ w.length := start_fits .. 
    have jb : j ≤ w.length := start_fits ..
    obtain ⟨v,pair,left,right⟩ := certified_pair w s names a p (by omega) fit first period space tables
    have copy₁ := Lax808846Proofs.Reasoning.Run.assign (x := "queryI") (read_scalar (B := B) left (show best < B by omega))
    let u := v.setVar "queryI" best
    have copy₂ := Lax808846Proofs.Reasoning.Run.assign (x := "queryJ") (read_scalar (B := B)
      (show u.vars "runner"=j by simpa [u] using right) (show j < B by omega))
    let d := u.setVar "queryJ" j
    have copy := copy₁.seq copy₂
    have both := pair.seq copy
    let frame := Com.seq (twoRanks dummy) (.seq (.assign "queryI" (.var "best")) (.assign "queryJ" (.var "runner")))
    have sp := keep_space space both rfl (show "length"∉frame.wvars by decide) (show "stride"∉frame.wvars by decide)
    obtain ⟨z,lce,out⟩ := lce_native w d names best j ib jb (by simp [d,u]) (by simp [d]) sp (keep_tables tables both rfl)
    have correct := rank_lce_correct w best j ib jb
    have fitL : rankLCE w best j < B := by have := correct.1.1; omega
    have preserved := ((both.seq lce).frame_var "period" (by change "period"∉(Com.seq frame (lceLookup dummy)).wvars; decide)).trans period
    obtain ⟨t,compare,result⟩ := compare_rotations z out preserved fitL (by omega) (by omega)
    have process := pair.seq ((copy₁.seq (copy₂.seq lce)).seq compare)
    have run := Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "primitive" (.lit 1))
      (cond.trans (congrArg some (by simp [show ¬p < 2 by omega]))) process
    refine ⟨t,run,?_⟩
    change t.vars "primitive"=(if p ≤ 1 then true else decide (rankLCE w best j < p)).toNat
    rw [if_neg single,result]
    by_cases h : rankLCE w best j < p <;> simp [h]
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridProbeMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.Repetition
def wordAt {A : Type} (rev : Bool) (w : List A) := if rev then w.reverse else w
def posAt (rev : Bool) (n i : ℕ) := if rev then n-i else i
@[simp] theorem wordAt_length {A : Type} (rev : Bool) (w : List A) : (wordAt rev w).length=w.length := by cases rev <;> simp [wordAt]
private theorem coord_eval {B n i : ℕ} (rev : Bool) (x : String) (s : Env) (len : s.vars "length"=n)
    (cell : s.vars x=i) (fit : i ≤ n) (nf : n < B) : (coord rev x).evalB B s=some (posAt rev n i) := by
  cases rev
  · exact read_scalar cell (show i < B by omega)
  · exact evalB_bin (op := .sub) (read_scalar len nf) (read_scalar cell (by omega)) (show n-i < B by omega)
theorem grid_lce {B q : ℕ} (w : List (Fin q)) (rev : Bool) (names : SuffixNames) (s : Env) (i j : ℕ)
    (lo : s.vars "anchor"=i) (hi : s.vars "shifted"=j) (a : i ≤ w.length) (b : j ≤ w.length)
    (space : QuerySpace B w.length s) (tables : SuffixTables s (wordAt rev w) names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (queryGrid rev names) s t 60 ∧
      t.vars "minimum"=rankLCE (wordAt rev w) (posAt rev w.length i) (posAt rev w.length j) := by
  have nf := space.fits
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "queryI") (coord_eval rev _ s space.length lo a (by omega : w.length < B))
  let u := s.setVar "queryI" (posAt rev w.length i)
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "queryJ")
    (coord_eval rev "shifted" u (by simpa [u] using space.length) (by simpa [u] using hi) b (by omega : w.length < B))
  let v := u.setVar "queryJ" (posAt rev w.length j)
  have prep := first.seq second
  have sp : QuerySpace B (wordAt rev w).length v := by
    rw [wordAt_length]; exact keep_space space prep rfl (by change "length"∉["queryI","queryJ"]; decide) (by change "stride"∉["queryI","queryJ"]; decide)
  have lim (k : ℕ) (fit : k ≤ w.length) : posAt rev w.length k ≤ (wordAt rev w).length := by
    rw [wordAt_length]; cases rev <;> simp [posAt,fit]
  obtain ⟨t,look,result⟩ := lce_native _ v names _ _ (lim _ a) (lim _ b)
    (by simp [v,u]) (by simp [v]) sp (keep_tables tables prep rfl)
  exact ⟨t,(prep.seq look).mono (by cases rev <;> decide),result⟩
theorem extents_native {q B : ℕ} (w : List (Fin q)) (forward backward : SuffixNames) (s : Env) (p b : ℕ)
    (anchor : s.vars "anchor"=b) (far : s.vars "shifted"=b+p) (fit : b+p ≤ w.length)
    (space : QuerySpace B w.length s) (index : SuffixTables s w forward) (mirror : SuffixTables s w.reverse backward) :
    let D := suffixPowerIndex w
    ∃ t, Lax808846Proofs.Reasoning.Run B (extentsCode forward backward) s t 128 ∧
      t.vars "rangeA"=b-D.left p b ∧ t.vars "rangeEnd"=b+D.right p b := by
  intro D
  let dummy : SuffixNames := ⟨"","","",""⟩
  let l := D.left p b
  let r := D.right p b
  obtain ⟨u,back,left⟩ := grid_lce w true backward s b (b+p) anchor far (by omega) fit space mirror
  have nf := space.fits
  have limL := (D.left_ok p b fit).1
  have limR := (rank_lce_correct w b (b+p) (by omega) fit).1.1
  change b+r ≤ w.length at limR
  have saved := (back.frame_var "anchor" (by change "anchor"∉(queryGrid true dummy).wvars; decide)).trans anchor
  have sub := Lax808846Proofs.Reasoning.Run.assign (x := "rangeA") (evalB_bin (op := .sub)
    (read_scalar saved (by omega : b < B)) (read_scalar (show u.vars "minimum"=l from left) (show l < B by dsimp [l]; omega))
    (show b-l < B by omega))
  let v := u.setVar "rangeA" (b-l)
  have prev := back.seq sub
  let temp := Com.seq (queryGrid true dummy) (.assign "rangeA" (.sub (.var "anchor") (.var "minimum")))
  have frame (x : String) (h : x∉temp.wvars) := prev.frame_var x h
  have sp := keep_space space prev rfl (show "length"∉temp.wvars by decide) (show "stride"∉temp.wvars by decide)
  obtain ⟨z,front,right⟩ := grid_lce w false forward v b (b+p) ((frame _ (by decide)).trans anchor)
    ((frame _ (by decide)).trans far) (by omega) fit sp (keep_tables index prev rfl)
  have bval := ((prev.seq front).frame_var "anchor" (by change "anchor"∉(Com.seq temp (queryGrid false dummy)).wvars; decide)).trans anchor
  have add := Lax808846Proofs.Reasoning.Run.assign (x := "rangeEnd") (evalB_bin (op := .add)
    (read_scalar bval (by omega : b < B)) (read_scalar (show z.vars "minimum"=r from right) (show r < B by omega))
    (show b+r < B by omega))
  have kept : z.vars "rangeA"=b-l := (front.frame_var _ (by change "rangeA"∉(queryGrid false dummy).wvars; decide)).trans (by simp [v])
  exact ⟨_,back.seq (sub.seq (front.seq add)),by simpa using kept,by simp [r]⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.AlignmentMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
theorem grid_candidate {a b p : ℕ} (hp : 0 < p) (div : p∣b) (lo : a ≤ b) : b=gridAfter a p ↔ b < a+p := by
  obtain ⟨other,lower,upper⟩ := grid_after (i := a) hp
  constructor
  · rintro rfl; exact upper
  · intro high
    rcases lt_trichotomy b (gridAfter a p) with less|eq|more
    · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt less) (Nat.dvd_sub other div)
      omega
    · exact eq
    · have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt more) (Nat.dvd_sub div other)
      omega
def spanCount (lo hi p : ℕ) := min p (hi-lo-p+1)
theorem offset_count {B lo hi p : ℕ} (s : Env) (a : s.vars "rangeA"=lo) (b : s.vars "rangeEnd"=hi)
    (period : s.vars "period"=p) (small : hi+1 < B) (low : lo ≤ hi) (pf : p < B) :
    ∃ t, Lax808846Proofs.Reasoning.Run B offsetCode s t 13 ∧ t.vars "offsetCount"=spanCount lo hi p := by
  have upper := read_scalar b (show hi < B by omega)
  have left := read_scalar a (show lo < B by omega)
  have width := read_scalar period pf
  have sub := evalB_bin (op := .sub) upper left (show hi-lo < B by omega)
  have gap := evalB_bin (op := .sub) sub width (show hi-lo-p < B by omega)
  have count := evalB_bin (op := .add) gap (evalB_lit (show 1 < B by omega)) (show hi-lo-p+1 < B by omega)
  have clip := evalB_bin (op := .sub) width count (show p-(hi-lo-p+1) < B by omega)
  have final := evalB_bin (op := .sub) width clip (show p-(p-(hi-lo-p+1)) < B by omega)
  have op := Lax808846Proofs.Reasoning.Run.assign (x := "offsetCount") final
  exact ⟨_,op.mono (by decide),by simp [spanCount]; omega⟩
private theorem if_skip {B K : ℕ} (s : Env) (guard : Cond) (body : Com) (P : Env → Prop) (claim : Prop) [Decidable claim]
    (check : guard.evalB B s=some (decide claim))
    (yes : claim → ∃ t, Lax808846Proofs.Reasoning.Run B body s t K ∧ P t) (no : ¬claim → P s) (pos : 1 ≤ K) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (.ite guard body .skip) s t (1+guard.size+K) ∧ P t := by
  by_cases h : claim
  · obtain ⟨t,run,last⟩ := yes h
    exact ⟨t,Lax808846Proofs.Reasoning.Run.ite_true (by simpa [h] using check) run,last⟩
  · exact ⟨s,(Lax808846Proofs.Reasoning.Run.ite_false (by simpa [h] using check)
      Lax808846Proofs.Reasoning.Run.skip).mono (by omega),no h⟩
theorem valid_band_native {B q : ℕ} (w : Word q) (names : SuffixNames) (s : Env) (lo hi p b : ℕ)
    (left : s.vars "rangeA"=lo) (right : s.vars "rangeEnd"=hi) (per : s.vars "period"=p)
    (anchor : s.vars "anchor"=b) (zero : s.vars "offsetCount"=0)
    (fit : b+p ≤ w.length) (start : lo ≤ b) (endFit : hi ≤ w.length) (hp : 0 < p) (div : p∣b) (two : 2 < B)
    (space : QuerySpace B w.length s) (table : SuffixTables s w names) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (validBand names) s t 240 ∧ t.vars "offsetCount"=
      (if b=gridAfter lo p ∧ lo+p ≤ hi ∧ bandPrimitive w lo p=true then spanCount lo hi p else 0) := by
  let ready := b=gridAfter lo p ∧ lo+p ≤ hi ∧ bandPrimitive w lo p=true
  let P := fun t : Env => t.vars "offsetCount"=if ready then spanCount lo hi p else 0
  let edge := Lax808846Proofs.Imp.Expr.add (.var "rangeA") (.var "period")
  have nf := space.fits
  have endVal := evalB_bin (op := .add) (read_scalar left (show lo < B by omega))
    (read_scalar per (show p < B by omega)) (show lo+p < B by omega)
  have top := evalB_bin (op := .add) (read_scalar right (show hi < B by omega)) (evalB_lit (show 1 < B by omega)) (show hi+1 < B by omega)
  have canonical := grid_candidate (a := lo) hp div start
  have first := evalB_condLt (read_scalar anchor (show b < B by omega)) endVal
  have second := evalB_condLt endVal top
  have inactive (fail : ¬ready) : P s := by simpa [P,fail] using zero
  have test (canon : b < lo+p) (wide : lo+p < hi+1) :
      ∃ t, Lax808846Proofs.Reasoning.Run B (testPrimitive names) s t 217 ∧ P t := by
    obtain ⟨u,prime,bool⟩ := band_test_native w s names lo p left per (by omega) two space table
    let dummy : SuffixNames := ⟨"","","",""⟩
    have frame (x : String) (h : x∉(bandTest dummy).wvars) := prime.frame_var x h
    have flag := read_scalar bool (show (bandPrimitive w lo p).toNat < B by cases bandPrimitive w lo p <;> simp <;> omega)
    have cond := evalB_condEq flag (evalB_lit (show 1 < B by omega))
    have flagCheck : (Cond.eq (.var "primitive") (.lit 1)).evalB B u=some (decide (bandPrimitive w lo p=true)) := by
      rw [cond]; cases bandPrimitive w lo p <;> rfl
    obtain ⟨t,doCount,last⟩ := if_skip (K := 13) u _ offsetCode P _ flagCheck (fun pass => by
      obtain ⟨v,run,out⟩ := offset_count (B := B) u ((frame _ (by decide)).trans left) ((frame _ (by decide)).trans right)
        ((frame _ (by decide)).trans per) (by omega) (by omega) (by omega)
      have yes : ready := ⟨canonical.mpr canon,by omega,pass⟩
      exact ⟨v,run,by simpa [P,yes] using out⟩) (fun fail => by
      have no : ¬ready := fun z => fail z.2.2
      simpa [P,no] using (frame "offsetCount" (by decide)).trans zero) (by decide)
    exact ⟨t,prime.seq doCount,last⟩
  obtain ⟨t,run,last⟩ := if_skip (K := 225) s _ (.ite (.lt edge (.add (.var "rangeEnd") (.lit 1))) (testPrimitive names) .skip) P _ first
    (fun canon => by
      obtain ⟨v,sub,out⟩ := if_skip (K := 217) s _ _ P (lo+p < hi+1) second (test canon)
        (fun fail => inactive (fun yes => by have h : lo+p ≤ hi := yes.2.1; omega)) (by decide)
      exact ⟨v,sub.mono (by decide),out⟩)
    (fun fail => inactive (fun ready => fail (canonical.mp ready.1))) (by decide)
  exact ⟨t,run.mono (by decide),last⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridPlanMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def outputRecords (s : Env) (p : ℕ) := (List.range (s.vars "offsetCount")).map fun j =>
  let i := s.vars "rangeA"+j
  PowerRecord.mk i p ((s.vars "rangeEnd"-i)/p+1)
theorem plan_native {B q : ℕ} (w : Word q) (forward backward : SuffixNames) (s : Env) (b p : ℕ)
    (bv : s.vars "anchor"=b) (pv : s.vars "period"=p) (bound : b ≤ w.length) (width : p ≤ w.length) (hp : 0 < p) (div : p∣b)
    (word : 2*w.length+2 < B) (space : QuerySpace B w.length s)
    (idx : SuffixTables s w forward) (mirror : SuffixTables s w.reverse backward) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (planCode forward backward) s t 378 ∧
      outputRecords t p=probeRecords (suffixPowerIndex w) p b := by
  let D := suffixPowerIndex w
  let dummy : SuffixNames := ⟨"","","",""⟩
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "offsetCount") (evalB_lit (σ := s) (show 0 < B by omega))
  let v := s.setVar "offsetCount" 0
  have add := Lax808846Proofs.Reasoning.Run.assign (x := "shifted")
    (evalB_bin (op := .add) (read_scalar (show v.vars "anchor"=b by simpa [v] using bv) (show b < B by omega))
      (read_scalar (show v.vars "period"=p by simpa [v] using pv) (show p < B by omega)) (show b+p < B by omega))
  let u := v.setVar "shifted" (b+p)
  have prep := zero.seq add
  have sp := keep_space space prep rfl (by decide) (by decide)
  have shifted : u.vars "shifted"=b+p := by simp [u]
  have test := evalB_condLt (read_scalar shifted (show b+p < B by omega)) (read_scalar sp.stride (show w.length+1 < B by omega))
  by_cases fit : b+p ≤ w.length
  · obtain ⟨a,ext,left,right⟩ := extents_native w forward backward u p b (by simpa [u,v] using bv) shifted fit sp
      (keep_tables idx prep rfl) (keep_tables mirror prep rfl)
    let lo := b-D.left p b
    let hi := b+D.right p b
    have hf := (rank_lce_correct w b (b+p) (by omega) fit).1.1
    change hi ≤ w.length at hf
    have frame (x : String) (h : x∉(extentsCode dummy dummy).wvars) := ext.frame_var x h
    have esp := keep_space sp ext rfl (show "length"∉(extentsCode dummy dummy).wvars by decide)
      (show "stride"∉(extentsCode dummy dummy).wvars by decide)
    obtain ⟨t,select,count⟩ := valid_band_native w forward a lo hi p b left right
      ((frame _ (by decide)).trans (by simpa [u,v] using pv)) ((frame _ (by decide)).trans (by simpa [u,v] using bv))
      ((frame _ (by decide)).trans (by simp [u,v])) fit (Nat.sub_le ..) hf hp div (by omega) esp (keep_tables (keep_tables idx prep rfl) ext rfl)
    have accept := Lax808846Proofs.Reasoning.Run.ite_true (d := .skip)
      (test.trans (congrArg some (by simp [show b+p < w.length+1 by omega]))) (ext.seq select)
    have aVal : t.vars "rangeA"=lo := (select.frame_var _ (by change "rangeA"∉(validBand dummy).wvars; decide)).trans left
    have eVal : t.vars "rangeEnd"=hi := (select.frame_var _ (by change "rangeEnd"∉(validBand dummy).wvars; decide)).trans right
    refine ⟨t,(prep.seq accept).mono (by decide),?_⟩
    change outputRecords t p=(if b+p ≤ w.length ∧ b=gridAfter lo p ∧ lo+p ≤ hi ∧ bandPrimitive w lo p=true then _ else [])
    by_cases good : b=gridAfter lo p ∧ lo+p ≤ hi ∧ bandPrimitive w lo p=true
    · simp only [if_pos (And.intro fit good),if_pos good] at count ⊢
      simp [outputRecords,count,aVal,eVal,alignments,spanCount,List.map_map,Function.comp_def,hi,lo,D]
    · rw [if_neg (fun h => good h.2)]
      simp [outputRecords,count,good]
  · let c := Com.seq (extentsCode forward backward) (validBand forward)
    have op := Lax808846Proofs.Reasoning.Run.ite_false (c := c)
      (test.trans (congrArg some (by simp [show ¬b+p < w.length+1 by omega]))) Lax808846Proofs.Reasoning.Run.skip
    exact ⟨u,(prep.seq op).mono (by decide),by simp [outputRecords,u,v,probeRecords,fit]⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.PowerUniqueness
section
namespace BackreferenceMatching.Repetition
variable {α : Type}
private theorem disjoint_groups {X Y : Type} (f : X → List Y) {xs : List X} (unique : xs.Nodup)
    (items : ∀ x∈xs, (f x).Nodup) (separate : ∀ a b y, y∈f a → y∈f b → a=b) : (xs.flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨items,unique.imp ?_⟩
  intro a b ne
  apply List.disjoint_left.mpr
  intro y ha hb
  exact ne (separate a b y ha hb)
private theorem probe_location {w : List α} (D : PowerIndex w) {p b : ℕ} {r : PowerRecord}
    (mem : r∈probeRecords D p b) : r.period=p ∧ ∃ A : AgreementBand w p,
      b=gridAfter A.lo p ∧ A.lo ≤ r.start ∧ r.start+p ≤ A.hi := by
  dsimp only [probeRecords] at mem
  split at mem
  · rename_i yes
    obtain ⟨fit,canon,wide,_⟩ := yes
    let A := bandAt (D.left_ok p b fit) (D.right_ok p b fit)
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
    obtain ⟨lo,_,last⟩ := (mem_alignments A.lo A.hi p i wide).mp hit
    exact ⟨rfl,A,canon,lo,last⟩
  · simp at mem
private theorem probe_nodup {w : List α} (D : PowerIndex w) (p b : ℕ) : (probeRecords D p b).Nodup := by
  dsimp only [probeRecords]
  split
  · apply List.Nodup.map (fun _ _ eq => congrArg PowerRecord.start eq)
    apply List.Nodup.map (fun _ _ eq => Nat.add_left_cancel eq)
    exact List.nodup_range
  · exact List.nodup_nil
theorem records_nodup {w : List α} (D : PowerIndex w) : (records D).Nodup := by
  apply disjoint_groups _ List.nodup_range
  · intro u _
    apply disjoint_groups _ List.nodup_range (fun z _ => probe_nodup D (u+1) (z*(u+1)))
    intro x y r hx hy
    obtain ⟨_,A,ax,al,ar⟩ := probe_location D hx
    obtain ⟨_,B,bx,bl,br⟩ := probe_location D hy
    have same := A.unique B (b := r.start) ⟨al,by omega⟩ ⟨bl,by omega⟩
    have eq : x*(u+1)=y*(u+1) := ax.trans ((congrArg (fun n => gridAfter n (u+1)) same.1).trans bx.symm)
    exact Nat.eq_of_mul_eq_mul_right (by omega) eq
  · intro x y r hx hy
    obtain ⟨i,_,u⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,_,v⟩ := List.mem_flatMap.mp hy
    have p := (probe_location D u).1
    have q := (probe_location D v).1
    omega
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.RecordBudget
section
namespace BackreferenceMatching.Repetition
private theorem lift_records {α : Type} {w : List α} (rs : List PowerRecord)
    (ok : ∀ r∈rs, ∃ P : LocalPower w, P.record=r) :
    ∃ ps : List (LocalPower w), ps.map LocalPower.record=rs := by
  induction rs with
  | nil => exact ⟨[],rfl⟩
  | cons r rs ih =>
    obtain ⟨P,eq⟩ := ok r (by simp)
    obtain ⟨ps,h⟩ := ih (fun t ht => ok t (by simp [ht]))
    exact ⟨P::ps,by simp [eq,h]⟩
private theorem list_to_set_sum {X : Type} [DecidableEq X] (f : X → ℕ) (xs : List X) (distinct : xs.Nodup) :
    (xs.map f).sum=∑ x∈xs.toFinset, f x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    simp [ih tail,fresh]
/-- The actual scan visits each candidate once, with total unary input
length bounded by the primitive-square charging argument. -/
theorem record_exponents {α : Type} {w : List α} (D : PowerIndex w) :
    ((records D).map PowerRecord.exponent).sum ≤ 4*(w.length+1)*(w.length.log2+1) := by
  classical
  obtain ⟨ps,same⟩ := lift_records (records D) (fun r h => (all_records D r).mp h)
  have distinct := records_nodup D
  rw [←same] at distinct ⊢
  have unique : ps.Nodup := List.Nodup.of_map _ distinct
  have eq : ((ps.map LocalPower.record).map PowerRecord.exponent).sum=(ps.map LocalPower.exponent).sum := by
    simp [List.map_map,Function.comp_def,LocalPower.record]
  rw [eq,list_to_set_sum _ _ unique]
  exact total_exponents ps.toFinset
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.RecordArgumentMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def offsetRecord (s : Env) (p k : ℕ) : PowerRecord :=
  let i := s.vars "rangeA"+k
  ⟨i,p,(s.vars "rangeEnd"-i)/p+1⟩
theorem record_inside {X : Type} {w : List X} {r : PowerRecord}
    (represented : ∃ P : LocalPower w, P.record=r) : 2 ≤ r.exponent ∧ r.start+r.period*r.exponent ≤ w.length := by
  obtain ⟨P,rfl⟩ := represented
  have eq := congrArg List.length P.decomposition
  simp only [List.length_append,copies_length] at eq
  exact ⟨P.atLeastTwo,by change P.leftPart.length+P.root.length*P.exponent ≤ _; rw [Nat.mul_comm]; omega⟩
theorem emitted_inside {q : ℕ} (w : Word q) (t : Env) (p b k : ℕ) (hp : 0 < p) (inside : k < t.vars "offsetCount")
    (spec : outputRecords t p=probeRecords (suffixPowerIndex w) p b) :
    let r := offsetRecord t p k
    2 ≤ r.exponent ∧ r.start+p*r.exponent ≤ w.length ∧ t.vars "rangeEnd" ≤ w.length := by
  intro r
  have mem : r∈probeRecords (suffixPowerIndex w) p b := by
    rw [←spec]; exact List.mem_map.mpr ⟨k,List.mem_range.mpr inside,rfl⟩
  obtain ⟨pos,bound⟩ := record_inside (probe_sound (suffixPowerIndex w) p b hp r mem)
  change r.start+p*r.exponent ≤ w.length at bound
  have high : (t.vars "rangeEnd"-r.start)/p < r.exponent := Nat.lt_succ_self _
  have gap := (Nat.div_lt_iff_lt_mul hp).mp high
  rw [Nat.mul_comm] at gap
  exact ⟨pos,bound,by omega⟩
theorem arguments_native {B n p i : ℕ} (s : Env) (initial : s.vars "alignment"=i) (per : s.vars "period"=p)
    (hp : 0 < p) (pf : p < B) (nf : n+1 < B) (hi : s.vars "rangeEnd" ≤ n)
    (space : (offsetRecord s p i).start+p*(offsetRecord s p i).exponent ≤ n) :
    let r := offsetRecord s p i
    ∃ t, Lax808846Proofs.Reasoning.Run B recordArguments s t 12 ∧ t.vars "recordStart"=r.start ∧
      t.vars "exponent"=r.exponent := by
  intro r
  let lo := s.vars "rangeA"
  let top := s.vars "rangeEnd"
  have start : lo+i ≤ n := by change lo+i+_ ≤ n at space; omega
  have loc := Lax808846Proofs.Reasoning.Run.assign (x := "recordStart") (evalB_bin (op := .add)
    (read_scalar (show s.vars "rangeA"=lo from rfl) (show lo < B by omega))
    (read_scalar initial (show i < B by omega)) (show lo+i < B by omega))
  let v := s.setVar "recordStart" (lo+i)
  have exp : r.exponent ≤ n := by
    have le := Nat.mul_le_mul_right r.exponent hp
    simp only [Nat.one_mul] at le; change r.start+p*r.exponent ≤ n at space; omega
  have h : top < B := by change s.vars "rangeEnd" < B; omega
  have sub := evalB_bin (op := .sub) (read_scalar (show v.vars "rangeEnd"=top by simp [v,top]) h)
    (read_scalar (show v.vars "recordStart"=lo+i by simp [v]) (show lo+i < B by omega)) (show top-(lo+i) < B by omega)
  have quotient := evalB_bin (op := .div) sub (read_scalar (show v.vars "period"=p by simpa [v] using per) pf)
    (show (top-(lo+i))/p < B from (Nat.div_le_self ..).trans_lt (by omega))
  have one := Lax808846Proofs.Reasoning.Run.assign (x := "exponent") (evalB_bin (op := .add) quotient (evalB_lit (show 1 < B by omega))
    (show (top-(lo+i))/p+1 < B from exp.trans_lt (by omega)))
  exact ⟨_,loc.seq one,by simp [v,lo,r,offsetRecord],by simp [lo,top,r,offsetRecord]⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordBufferMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def recordBanks : List String := ["savedStart","savedPeriod","savedExponent"]
theorem RecordBuffer.frame {xs : List PowerRecord} {s t : Env} (h : RecordBuffer s xs)
    (len : t.vars "numRecords"=s.vars "numRecords") (arr : ∀ x, x∈recordBanks → t.arrs x=s.arrs x) : RecordBuffer t xs := by
  refine ⟨len.trans h.count,?_⟩
  intro i r hr
  have eq : recordCell t i=recordCell s i := by
    simp only [recordCell,arr "savedStart" (by decide),arr "savedPeriod" (by decide),arr "savedExponent" (by decide)]
  exact eq.trans (h.cell i r hr)
theorem save_record {B : ℕ} (s : Env) (xs : List PowerRecord) (r : PowerRecord) (buf : RecordBuffer s xs)
    (start : s.vars "recordStart"=r.start) (period : s.vars "period"=r.period) (exp : s.vars "exponent"=r.exponent)
    (rf : r.start < B ∧ r.period < B ∧ r.exponent < B) (cf : xs.length+1 < B)
    (space : ∀ x, x∈recordBanks → xs.length < (s.arrs x).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B saveRecord s t 13 ∧ RecordBuffer t (xs++[r]) := by
  let k := xs.length
  have idx := read_scalar buf.count (show xs.length < B by omega)
  have one := Lax808846Proofs.Reasoning.Run.store (a := "savedStart") idx (read_scalar start rf.1) (space _ (by decide))
  let a := s.setArr "savedStart" k r.start
  have two := Lax808846Proofs.Reasoning.Run.store (a := "savedPeriod") (read_scalar (show a.vars "numRecords"=k from buf.count) (show k < B by dsimp [k]; omega))
    (read_scalar (show a.vars "period"=r.period from period) rf.2.1)
    (show k < (a.arrs "savedPeriod").length by simpa [a,Env.setArr] using space "savedPeriod" (by decide))
  let b := a.setArr "savedPeriod" k r.period
  have three := Lax808846Proofs.Reasoning.Run.store (a := "savedExponent") (read_scalar (show b.vars "numRecords"=k from buf.count) (show k < B by dsimp [k]; omega))
    (read_scalar (show b.vars "exponent"=r.exponent from exp) rf.2.2)
    (show k < (b.arrs "savedExponent").length by simpa [b,a,Env.setArr] using space "savedExponent" (by decide))
  let c := b.setArr "savedExponent" k r.exponent
  have inc := advance (B := B) c "numRecords" k buf.count cf
  let t := c.setVar "numRecords" (k+1)
  refine ⟨t,one.seq (two.seq (three.seq inc)),⟨by simp [t,k],?_⟩⟩
  intro i v h
  have ar : t.arrs "savedStart"=(s.arrs "savedStart").set k r.start := by simp [t,c,b,a,Env.setArr]
  have pr : t.arrs "savedPeriod"=(s.arrs "savedPeriod").set k r.period := by simp [t,c,b,a,Env.setArr]
  have er : t.arrs "savedExponent"=(s.arrs "savedExponent").set k r.exponent := by simp [t,c,b,a,Env.setArr]
  simp only [recordCell,ar,pr,er]
  by_cases before : i < xs.length
  · have ne : k≠i := by dsimp [k]; omega
    simp only [List.getElem?_set_ne ne]
    exact buf.cell i v (by simpa [List.getElem?_append_left before] using h)
  · obtain ⟨hit,_⟩ := List.getElem?_eq_some_iff.mp h
    have atEnd : i=xs.length := by simp at hit; omega
    subst i
    have same : r=v := by simpa using h
    rw [←same,List.getElem?_set_self (space "savedStart" (by decide)),
      List.getElem?_set_self (space "savedPeriod" (by decide)),List.getElem?_set_self (space "savedExponent" (by decide))]
    rfl
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.ComputedTabulation
section
namespace BackreferenceMatching.ArrayRAM
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.SubstringIndex.RadixMachine
structure MapFrame (s t : Env) (regs : List String) (dst : String) : Prop where
  scalar : ∀ x∈regs, t.vars x=s.vars x
  array : ∀ x, x≠dst → t.arrs x=s.arrs x
/-- Tabulate a bounded scalar subprogram. All source arrays survive each
iteration, and the scalar inputs listed in regs remain available throughout. -/
theorem computed_map {B n C : ℕ} (s : Env) (kernel : Com) (dst limit value : String) (regs : List String) (f : Fin n → ℕ)
    (count : s.vars limit=n) (small : n < B) (space : n ≤ (s.arrs dst).length)
    (noIndex : "itemIndex"∉regs) (includes : limit∈regs) (kept : ∀ x∈regs,x∉kernel.wvars)
    (indexKept : "itemIndex"∉kernel.wvars) (arrays : kernel.warrs=[])
    (fits : ∀ i, f i < B) (entry : ∀ i : Fin n, ∀ u : Env, u.vars "itemIndex"=i.val → MapFrame s u regs dst →
      ∃ v, Lax808846Proofs.Reasoning.Run B kernel u v C ∧ v.vars value=f i) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (computedMap kernel dst limit value) s t ((C+11)*n+6) ∧ Window t dst n f := by
  let I k (u : Env) := u.vars "itemIndex"=k ∧ MapFrame s u regs dst ∧ (u.arrs dst).length=(s.arrs dst).length ∧
    ∀ i : Fin n, i.val < k → (u.arrs dst)[i.val]?=some (f i)
  have init : I 0 (s.setVar "itemIndex" 0) := ⟨by simp,⟨fun x hx => by
    have ne : x≠"itemIndex" := fun e => noIndex (e ▸ hx)
    simp [Env.setVar,ne],fun _ _ => rfl⟩,rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have item k (lt : k < n) u (h : I k u) :
      ∃ v, Lax808846Proofs.Reasoning.Run B (mapBody kernel dst value) u v (C+3) ∧ v.vars "itemIndex"=k ∧ I (k+1) (v.setVar "itemIndex" (k+1)) := by
    obtain ⟨idx,frame,len,old⟩ := h
    let i : Fin n := ⟨k,lt⟩
    obtain ⟨v,go,result⟩ := entry i u idx frame
    have key := (go.frame_var _ indexKept).trans idx
    have put := Lax808846Proofs.Reasoning.Run.store (a := dst) (read_scalar key (lt.trans small)) (read_scalar result (fits i))
      (show k < (v.arrs dst).length by rw [array_length go,len]; omega)
    let z := v.setArr dst k (f i)
    have run := go.seq put
    refine ⟨z,run,key,by simp,⟨?_,?_⟩,(array_length run dst).trans len,?_⟩
    · intro x hx
      have eq : x≠"itemIndex" := fun e => noIndex (e ▸ hx)
      simpa only [Env.setVar,if_neg eq,z,Env.setArr] using (go.frame_var x (kept x hx)).trans (frame.scalar x hx)
    · intro x ne
      have untouched := go.frame_arr x (by rw [arrays]; simp)
      simpa [z,Env.setArr,ne] using untouched.trans (frame.array x ne)
    · intro j before
      have data : z.arrs dst=(u.arrs dst).set k (f i) := by
        simp [z,Env.setArr,go.frame_arr dst (by rw [arrays]; simp)]
      change (z.arrs dst)[j.val]?=_
      rw [data]
      by_cases eq : j=i
      · subst j; exact List.getElem?_set_self (by change k < (u.arrs dst).length; rw [len]; omega)
      · have diff : k≠j.val := fun e => eq (Fin.ext e.symm)
        rw [List.getElem?_set_ne diff]; exact old j (by omega)
  obtain ⟨t,run,last⟩ := for_range "itemIndex" limit (mapBody kernel dst value) I small
    (fun _ _ h => ⟨h.1,(h.2.1.scalar limit includes).trans count⟩) item s init
  exact ⟨t,run,by rw [array_length run]; exact space,fun i => last.2.2.2 i i.isLt⟩
end BackreferenceMatching.ArrayRAM
end

-- BackreferenceMatching.AlignmentListMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
private structure AlignmentState (s t : Env) (p k : ℕ) (xs : List PowerRecord) : Prop where
  index : t.vars "alignment"=k
  count : t.vars "offsetCount"=s.vars "offsetCount"
  lo : t.vars "rangeA"=s.vars "rangeA"
  hi : t.vars "rangeEnd"=s.vars "rangeEnd"
  per : t.vars "period"=p
  buf : RecordBuffer t (xs++(outputRecords s p).take k)
  room : ∀ x, x∈recordBanks → xs.length+(outputRecords s p).length ≤ (t.arrs x).length
theorem emit_offsets {B q : ℕ} (w : Word q) (s : Env) (p b : ℕ) (xs : List PowerRecord)
    (period : s.vars "period"=p) (hp : 0 < p) (pf : p < B) (nf : w.length+1 < B)
    (buf : RecordBuffer s xs) (result : outputRecords s p=probeRecords (suffixPowerIndex w) p b)
    (bound : xs.length+(outputRecords s p).length < B)
    (space : ∀ x, x∈recordBanks → xs.length+(outputRecords s p).length ≤ (s.arrs x).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B emitAlignments s t (33*(outputRecords s p).length+6) ∧
      RecordBuffer t (xs++outputRecords s p) := by
  let out := outputRecords s p
  have size : out.length=s.vars "offsetCount" := by simp [out,outputRecords]
  let I k (u : Env) := AlignmentState s u p k xs
  have init : I 0 (s.setVar "alignment" 0) := ⟨by simp,by simp,by simp,by simp,by simpa using period,
    by simpa using buf.frame (show (s.setVar "alignment" 0).vars "numRecords"=s.vars "numRecords" by simp) (fun _ _ => rfl),space⟩
  have item k (lt : k < out.length) u (inv : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B emitOne u t 25 ∧ t.vars "alignment"=k ∧ I (k+1) (t.setVar "alignment" (k+1)) := by
    let r := offsetRecord s p k
    obtain ⟨high,inside,top⟩ := emitted_inside w s p b k hp (by omega) result
    have matchR : offsetRecord u p k=r := by simp [r,offsetRecord,inv.lo,inv.hi]
    obtain ⟨a,args,st,ex⟩ := arguments_native u inv.index inv.per hp pf nf (inv.hi ▸ top) (by rw [matchR]; exact inside)
    rw [matchR] at st ex
    have same := inv.buf.frame (args.frame_var _ (by decide)) (fun x _ => args.frame_arr x (by change x∉([] : List String); simp))
    have mem : out[k]=r := by simp [out,outputRecords,r,offsetRecord]
    have take : out.take k++[r]=out.take (k+1) := by rw [←mem,←List.take_concat_get lt,List.concat_eq_append]
    have used : (xs++out.take k).length=xs.length+k := by simp [List.length_take,Nat.min_eq_left lt.le]
    have eBound : r.exponent ≤ w.length := by
      have more := Nat.mul_le_mul_right r.exponent hp
      simp only [Nat.one_mul] at more
      change r.start+p*r.exponent ≤ w.length at inside; omega
    obtain ⟨t,put,newBuf⟩ := save_record a (xs++out.take k) r same st
      ((args.frame_var "period" (by decide)).trans inv.per) ex
      ⟨by change r.start+p*r.exponent ≤ w.length at inside; omega,pf,by omega⟩
      (by rw [used]; change xs.length+out.length < B at bound; omega)
      (fun x hx => by rw [array_length args,used]; have enough := inv.room x hx
                      change xs.length+out.length ≤ _ at enough; omega)
    have run := args.seq put
    have final : RecordBuffer t (xs++out.take (k+1)) := by simpa only [List.append_assoc,take] using newBuf
    refine ⟨t,run,(run.frame_var _ (by decide)).trans inv.index,by constructor <;> first
      | exact final.frame (by simp) (fun _ _ => rfl)
      | (simpa using (run.frame_var _ (by decide)).trans inv.count)
      | (simpa using (run.frame_var _ (by decide)).trans inv.lo)
      | (simpa using (run.frame_var _ (by decide)).trans inv.hi)
      | (simpa using (run.frame_var _ (by decide)).trans inv.per)
      | (intro x hx; change xs.length+out.length ≤ (t.arrs x).length; rw [array_length run]; exact inv.room x hx)
      | simp⟩
  obtain ⟨t,run,finished⟩ := for_range "alignment" "offsetCount" emitOne I (show out.length < B by change xs.length+out.length < B at bound; omega)
    (fun k u h => ⟨h.index,h.count.trans size.symm⟩) item s init
  exact ⟨t,run,by simpa only [show (outputRecords s p).take out.length=out from List.take_length] using finished.buf⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RecordBatches
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
def batches (f : ℕ → List PowerRecord) (k : ℕ) := (List.range k).flatMap f
theorem batches_succ (f : ℕ → List PowerRecord) (k : ℕ) : batches f (k+1)=batches f k++f k := by
  simp [batches,List.range_succ]
theorem batches_mono (f : ℕ → List PowerRecord) {j k : ℕ} (jk : j ≤ k) : (batches f j).length ≤ (batches f k).length := by
  induction k,jk using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => rw [batches_succ,List.length_append]; omega
/-- Run a producer for each counter value, concatenating the resulting
variable-length record batches in the three physical output arrays. -/
theorem batch_loop {n B : ℕ} (idx lim : String) (body : Com) (P : Env → Prop) (f : ℕ → List PowerRecord)
    (cost : ℕ → ℕ) (s : Env) (xs : List PowerRecord) (ln : s.vars lim=n) (nf : n < B)
    (dif : idx≠lim) (fresh : idx≠"numRecords") (iw : idx∉body.wvars) (lw : lim∉body.wvars)
    (stable : ∀ u k, P u → P (u.setVar idx k)) (start : P s) (buf : RecordBuffer s xs)
    (fits : xs.length+(batches f n).length < B)
    (room : ∀ x, x∈recordBanks → xs.length+(batches f n).length ≤ (s.arrs x).length)
    (item : ∀ k, k < n → ∀ u (prior : List PowerRecord), P u → u.vars idx=k → u.vars lim=n → RecordBuffer u prior →
      prior.length+(f k).length < B → (∀ x, x∈recordBanks → prior.length+(f k).length ≤ (u.arrs x).length) →
      ∃ v, Lax808846Proofs.Reasoning.Run B body u v (cost k) ∧ P v ∧ RecordBuffer v (prior++f k)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (forRange idx lim body) s t ((∑ k∈Finset.range n,(cost k+8))+6) ∧
      P t ∧ RecordBuffer t (xs++batches f n) := by
  let I k (t : Env) := t.vars idx=k ∧ t.vars lim=n ∧ P t ∧ RecordBuffer t (xs++batches f k) ∧
    ∀ x, x∈recordBanks → xs.length+(batches f n).length ≤ (t.arrs x).length
  have carry (u : Env) (k : ℕ) (ys : List PowerRecord) (old : RecordBuffer u ys) : RecordBuffer (u.setVar idx k) ys :=
    old.frame (by simp [Env.setVar,Ne.symm fresh]) (fun _ _ => rfl)
  have init : I 0 (s.setVar idx 0) :=
    ⟨by simp,by simpa [Env.setVar,Ne.symm dif] using ln,stable s 0 start,by simpa [batches] using carry s 0 xs buf,room⟩
  have each k (lt : k < n) u (inv : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B body u t (cost k) ∧ t.vars idx=k ∧ I (k+1) (t.setVar idx (k+1)) := by
    obtain ⟨pos,bound,pre,prior,capacity⟩ := inv
    have total := batches_mono f (show k+1 ≤ n from lt)
    rw [batches_succ,List.length_append] at total
    obtain ⟨v,run,next,written⟩ := item k lt u _ pre pos bound prior (by simp only [List.length_append]; omega)
      (fun x hx => by have := capacity x hx; simp only [List.length_append]; omega)
    have endBuf : RecordBuffer v (xs++batches f (k+1)) := by simpa only [List.append_assoc,batches_succ] using written
    exact ⟨v,run,(run.frame_var idx iw).trans pos,by simp,
      by simpa [Env.setVar,Ne.symm dif] using (run.frame_var lim lw).trans bound,stable v _ next,carry v _ _ endBuf,
      fun x hx => by change _ ≤ (v.arrs x).length; rw [array_length run]; exact capacity x hx⟩
  obtain ⟨t,run,last⟩ := weighted_range idx lim body I cost nf (fun _ _ h => ⟨h.1,h.2.1⟩) each s init
  exact ⟨t,run,last.2.2.1,last.2.2.2.1⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RenameArrays
section
namespace BackreferenceMatching.ArrayRAM.Rename
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
def env (p : Equiv.Perm String) (s : Env) : Env := {s with arrs := fun x => s.arrs (p.symm x)}
variable (p : Equiv.Perm String)
@[simp] theorem env_inverse (s : Env) : env p (env p.symm s)=s := by cases s; simp [env]
@[simp] theorem expr_size (e : Lax808846Proofs.Imp.Expr) : (expr p e).size=e.size := by
  induction e <;> simp_all [expr,Lax808846Proofs.Imp.Expr.size]
@[simp] theorem cond_size (b : Cond) : (cond p b).size=b.size := by cases b <;> simp [cond,Cond.size]
@[simp] theorem expr_value (B : ℕ) (s : Env) (e : Lax808846Proofs.Imp.Expr) :
    (expr p e).evalB B (env p s)=e.evalB B s := by
  induction e <;> simp_all [expr,Lax808846Proofs.Imp.Expr.evalB,env]
@[simp] theorem cond_value (B : ℕ) (s : Env) (b : Cond) :
    (cond p b).evalB B (env p s)=b.evalB B s := by cases b <;> simp [cond,Cond.evalB]
theorem env_store (s : Env) (x : String) (i v : ℕ) :
    (env p s).setArr (p x) i v=env p (s.setArr x i v) := by
  simp only [env,Env.setArr]
  congr 1
  funext y
  by_cases h : y=p x
  · subst y; simp
  · have ne : p.symm y≠x := fun eq => h (by simpa using congrArg p eq)
    simp [h,ne]
/-- Private names for one instance of an array algorithm can be changed
statically. The native command and its exact cost are transported together. -/
theorem transport {B k : ℕ} {c : Com} {s t : Env} (h : BigStepB B c s t k) :
    BigStepB B (code p c) (env p s) (env p t) k := by
  induction h with
  | skip => exact .skip
  | assign h =>
    simpa only [code,expr_size,env,Env.setVar] using BigStepB.assign (x := _) ((expr_value p _ _ _).trans h)
  | store hi hv fit =>
    simpa only [code,expr_size,env_store] using BigStepB.store (a := p _)
      ((expr_value p _ _ _).trans hi) ((expr_value p _ _ _).trans hv) (by simpa [env] using fit)
  | seq _ _ l r => exact .seq l r
  | ite_true h _ ih =>
    simpa only [code,cond_size] using BigStepB.ite_true (d := code p _) ((cond_value p _ _ _).trans h) ih
  | ite_false h _ ih =>
    simpa only [code,cond_size] using BigStepB.ite_false (c := code p _) ((cond_value p _ _ _).trans h) ih
  | while_true h _ _ one more =>
    simpa only [code,cond_size] using BigStepB.while_true ((cond_value p _ _ _).trans h) one more
  | while_false h =>
    simpa only [code,cond_size] using BigStepB.while_false (c := code p _) ((cond_value p _ _ _).trans h)
  | read h => exact .read h
  | write h =>
    simpa only [code,expr_size,env] using BigStepB.write ((expr_value p _ _ _).trans h)
theorem run {B k : ℕ} {c : Com} {s t : Env} (h : Lax808846Proofs.Reasoning.Run B c (env p.symm s) t k) :
    Lax808846Proofs.Reasoning.Run B (code p c) s (env p t) k := by
  obtain ⟨j,lt,head⟩ := h
  exact ⟨j,lt,by simpa only [env_inverse] using transport p head⟩
end BackreferenceMatching.ArrayRAM.Rename
end

-- BackreferenceMatching.DoublingKeys
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem sentinel_native {B n : ℕ} (v : Fin n → ℕ) (s : Env) (nf : n < B) (len : s.vars "length"=n)
    (src : Window s "numbered" n v) (space : n < (s.arrs "numbered").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B setSentinel s t 3 ∧
      Window t "numbered" (n+1) (fun i => rankAt v i.val) := by
  let t := s.setArr "numbered" n 0
  have run := Lax808846Proofs.Reasoning.Run.store (a := "numbered") (read_scalar len nf) (evalB_lit (by omega : 0 < B)) space
  refine ⟨t,run,by rw [array_length run]; exact space,?_⟩
  intro i
  have arr : t.arrs "numbered"=(s.arrs "numbered").set n 0 := by simp [t,Env.setArr]
  rw [arr]
  by_cases last : i.val=n
  · rw [last,List.getElem?_set_self space]; simp [rankAt]
  · have lt : i.val < n := by have := i.isLt; omega
    rw [List.getElem?_set_ne (Ne.symm last)]
    simpa only [rankAt,dif_pos lt] using src.get ⟨i.val,lt⟩
theorem keys_native {B n u m : ℕ} (v : Fin n → ℕ) (bound : ∀ i, v i < u) (s : Env)
    (nf : n < B) (uf : u < B) (sumfit : n+m < B) (packedFit : u*u < B)
    (len : s.vars "length"=n) (span : s.vars "span"=m) (radix : s.vars "radix"=u)
    (src : Window s "numbered" n v) (extra : n < (s.arrs "numbered").length)
    (room : ∀ k, k∈["high","low","packed"] → n ≤ (s.arrs k).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B keyCode s t (47*n+21) ∧
      Window t "high" n v ∧ Window t "low" n (fun i => rankAt v (i.val+m)) ∧
      Window t "packed" n (fun i => v i*u+rankAt v (i.val+m)) := by
  obtain ⟨a,zero,long⟩ := sentinel_native v s nf len src extra
  have short : Window a "numbered" n v := ⟨by rw [array_length zero]; exact src.size,fun i => by
    simpa only [rankAt,dif_pos i.isLt] using long.get ⟨i.val,by have := i.isLt; omega⟩⟩
  obtain ⟨b,copy,upper⟩ := copy_range (dstName := "high") (by decide) short (fun i => (bound i).trans uf)
    ((zero.frame_var "length" (by decide)).trans len) nf (by rw [array_length zero]; exact room _ (by simp))
  have init := zero.seq copy
  let index := fun i : Fin n => (⟨min (i.val+m) n,by omega⟩ : Fin (n+1))
  have L := ReadAt.scalar (B := B) (n := n) (dst := "low") "length" n (by decide) ((init.frame_var "length" (by decide)).trans len) nf
  have M := ReadAt.scalar (B := B) (n := n) (dst := "low") "span" m (by decide) ((init.frame_var "span" (by decide)).trans span) (by omega)
  have off := ReadAt.bin .add (ReadAt.index nf) M (fun i => by change i.val+m < B; have := i.isLt; omega)
  have clip : ReadAt B "low" b clippedOffset (fun i => (index i).val) := by
    have rw₁ := ReadAt.bin .sub L off (fun i => by change n-(i.val+m) < B; omega)
    have rw₂ := ReadAt.bin .sub L rw₁ (fun i => by change n-(n-(i.val+m)) < B; omega)
    intro i t k unchanged
    have eq := rw₂ i t k unchanged
    change _=some (n-(n-(i.val+m))) at eq
    exact eq.trans (congrArg some (by change n-(n-(i.val+m))=min (i.val+m) n; omega))
  have same (i : Fin n) : rankAt v (index i).val=rankAt v (i.val+m) := by
    by_cases fits : i.val+m < n
    · simp [index,Nat.min_eq_left fits.le]
    · simp [index,Nat.min_eq_right (by omega : n ≤ i.val+m),rankAt,fits]
  have lowFit (i : Fin n) : rankAt v (i.val+m) < u := by
    unfold rankAt; split
    · apply bound
    · have h := bound i; omega
  have lowRead := clip.get (idx := index) (long.copy (copy.frame_arr _ (by decide))) (by decide)
    (fun i => by rw [same]; exact (lowFit i).trans uf)
  obtain ⟨c,lower,low⟩ := map_native "low" _ _ ((init.frame_var "length" (by decide)).trans len) nf
    (by rw [array_length init]; exact room _ (by simp)) lowRead
  let ks := fun i : Fin n => rankAt v (i.val+m)
  have lw := low.map same
  have prev := init.seq lower
  have hi := upper.copy (lower.frame_arr _ (by decide))
  have dig := ReadAt.scalar (B := B) (n := n) (dst := "packed") "radix" u (by decide) ((prev.frame_var "radix" (by decide)).trans radix) uf
  have left := (ReadAt.index (dst := "packed") nf).get (idx := id) hi (by decide) (fun i => (bound i).trans uf)
  have right := (ReadAt.index (dst := "packed") nf).get (idx := id) lw (by decide) (fun i => (lowFit i).trans uf)
  have fits (i : Fin n) : v i*u+ks i < u*u := by
    have sep := Nat.mul_le_mul_right u (bound i)
    rw [Nat.succ_mul] at sep
    have digit : ks i < u := lowFit i
    omega
  have times := ReadAt.bin .mul left dig (fun i => by change v i*u < B; have := fits i; omega)
  have packed := ReadAt.bin .add times right (fun i => (fits i).trans packedFit)
  obtain ⟨t,write,tab⟩ := map_native "packed" _ _ ((prev.frame_var "length" (by decide)).trans len) nf
    (by rw [array_length prev]; exact room _ (by simp)) packed
  refine ⟨t,(zero.seq (copy.seq (lower.seq write))).mono ?_,hi.copy (write.frame_arr _ (by decide)),
    lw.copy (write.frame_arr _ (by decide)),tab⟩
  change 3+(12*n+6+(18*n+6+(17*n+6))) ≤ _
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPass
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem clear_native (B u : ℕ) (s : Env) (small : u < B) (len : s.vars "radix"=u) (space : u ≤ (s.arrs "hist").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B clearCode s t (11*u+6) ∧ Window t "hist" u (fun _ => 0) := by
  let I (k : ℕ) (v : Env) := v.vars "index"=k ∧ v.vars "radix"=u ∧ u ≤ (v.arrs "hist").length ∧
    ∀ j, j < k → (v.arrs "hist")[j]?=some 0
  have initial : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,space,fun _ h => by omega⟩
  have item (k : ℕ) (hk : k < u) (v : Env) (inv : I k v) :
      ∃ z, Lax808846Proofs.Reasoning.Run B clearBody v z 3 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    let z := v.setArr "hist" k 0
    have ix := hk.trans_le inv.2.2.1
    have write := Lax808846Proofs.Reasoning.Run.store (a := "hist") (read_scalar inv.1 (hk.trans small))
      (evalB_lit (by omega : 0 < B)) ix
    refine ⟨z,write,inv.1,by simp,by simpa [z] using inv.2.1,by simpa [z,Env.setArr] using inv.2.2.1,?_⟩
    intro j hj
    change (z.arrs "hist")[j]?=some 0
    have arr : z.arrs "hist"=(v.arrs "hist").set k 0 := by simp [z,Env.setArr]
    rw [arr]
    by_cases eq : k=j
    · subst j; exact List.getElem?_set_self ix
    · rw [List.getElem?_set_ne eq]; exact inv.2.2.2 j (by omega)
  obtain ⟨t,run,last⟩ := for_range "index" "radix" clearBody I small (fun _ _ h => ⟨h.1,h.2.1⟩) item s initial
  exact ⟨t,run,last.2.2.1,fun j => last.2.2.2 j.val j.isLt⟩
/-- One stable counting-sort pass, including clearing all reusable buckets.
The bound is independent of both the key distribution and the payload. -/
theorem stable_native {B n u : ℕ} (key payload : Fin n → ℕ) (keys : ∀ i, key i < u) (values : ∀ i, payload i < B)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n) (radix : s.vars "radix"=u)
    (tags : Window s "tag" n key) (data : Window s "payload" n payload)
    (hist : u ≤ (s.arrs "hist").length) (space : n ≤ (s.arrs "sorted").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B stablePass s t (39*n+29*u+26) ∧
      ∀ i : Fin n, (t.arrs "sorted")[destination key i]?=some (payload i) := by
  obtain ⟨a,clear,zero⟩ := clear_native B u s uf radix hist
  have atag := tags.copy (clear.frame_arr "tag" (by decide))
  obtain ⟨b,count,buckets⟩ := count_native key keys nf uf a ((clear.frame_var "length" (by decide)).trans len) atag zero
  have limit := ((count.frame_var "radix" (by decide)).trans (clear.frame_var "radix" (by decide))).trans radix
  obtain ⟨c,offset,starts⟩ := offsets_native key nf uf b limit buckets
  have size := ((offset.frame_var "length" (by decide)).trans ((count.frame_var "length" (by decide)).trans (clear.frame_var "length" (by decide)))).trans len
  have tag := (offset.frame_arr "tag" (by decide)).trans (count.frame_arr "tag" (by decide))
  have src := (offset.frame_arr "payload" (by decide)).trans ((count.frame_arr "payload" (by decide)).trans (clear.frame_arr "payload" (by decide)))
  have dst := (offset.frame_arr "sorted" (by decide)).trans ((count.frame_arr "sorted" (by decide)).trans (clear.frame_arr "sorted" (by decide)))
  obtain ⟨t,put,result⟩ := place_native key payload keys values nf uf c size (atag.copy tag) (data.copy src)
    (by rw [dst]; exact space) starts
  exact ⟨t,(clear.seq (count.seq (offset.seq put))).mono (by omega),result⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RadixPairs
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
def scatterPerm {n : ℕ} (key : Fin n → ℕ) : Fin n ≃ Fin n :=
  Equiv.ofBijective (scatterIndex key) (scatter_bijective key)
/-- Position of each input after sorting by low digit and then stably by high digit. -/
def pairPerm {n : ℕ} (hi lo : Fin n → ℕ) : Fin n ≃ Fin n :=
  (scatterPerm lo).trans (scatterPerm fun j => hi ((scatterPerm lo).symm j))
theorem pair_perm_lt {n : ℕ} (hi lo : Fin n → ℕ) (i j : Fin n) :
    pairPerm hi lo i < pairPerm hi lo j ↔
      hi i < hi j ∨ (hi i=hi j ∧ (lo i < lo j ∨ (lo i=lo j ∧ i < j))) := by
  let first := scatterPerm lo
  let digit := fun k => hi (first.symm k)
  change destination digit (first i) < destination digit (first j) ↔ _
  rw [destination_lt]
  have sorted : (first i).val < (first j).val ↔ lo i < lo j ∨ (lo i=lo j ∧ i < j) := destination_lt lo i j
  simp only [digit,Equiv.symm_apply_apply,sorted]
theorem sorted_pair {n : ℕ} (hi lo : Fin n → ℕ) (u : ℕ) (bound : ∀ i, lo i < u) :
    Monotone fun k => let src := (pairPerm hi lo).symm k; hi src*u+lo src := by
  intro i j ij
  let E := pairPerm hi lo
  let a := E.symm i
  let b := E.symm j
  change hi a*u+lo a ≤ hi b*u+lo b
  by_contra! bad
  have cmp := (packed_lt u _ _ _ _ (bound b) (bound a)).mp bad
  have lt : E b < E a := (pair_perm_lt hi lo b a).mpr (cmp.imp_right fun h => ⟨h.1,Or.inl h.2⟩)
  have ii : E a=i := E.apply_symm_apply i
  have jj : E b=j := E.apply_symm_apply j
  rw [ii,jj] at lt
  exact (not_lt_of_ge ij) lt
theorem ordinal_permute {n : ℕ} (v : Fin n → ℕ) (E : Fin n ≃ Fin n) (i : Fin n) :
    ordinal (fun k => v (E k)) i=ordinal v (E i) := by
  unfold ordinal
  congr 1
  apply Finset.card_bij (fun j _ => E j)
  · intro a ha; simpa using ha
  · intro a _ b _ eq; exact E.injective eq
  · intro b hb; exact ⟨E.symm b,by simpa using hb,E.apply_symm_apply b⟩
/-- On a sorted array a new key gets its current position plus one.
Subsequent occurrences of the same key keep the preceding ordinal. -/
theorem sorted_ordinal_at {n : ℕ} (v : Fin n → ℕ) (sorted : Monotone v) (i : Fin n)
    (boundary : ∀ j : Fin n, j.val+1=i.val → v j≠v i) : ordinal v i=i.val+1 := by
  have characterize (j : Fin n) : v j < v i ↔ j < i := by
    constructor
    · exact fun h => lt_of_not_ge (fun bad => (not_lt_of_ge (sorted bad)) h)
    · intro lt
      let prev : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
      have pv : prev.val+1=i.val := by have : j.val < i.val := lt; dsimp [prev]; omega
      have strict : v prev < v i := lt_of_le_of_ne (sorted (by change i.val-1 ≤ i.val; omega)) (boundary prev pv)
      exact lt_of_le_of_lt (sorted (show j ≤ prev by change j.val ≤ i.val-1; have : j.val < i.val := lt; omega)) strict
  have rules : Finset.univ.filter (fun j => v j < v i)=Finset.Iio i := by
    ext j; simp [characterize]
  simp [ordinal,rules]
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RadixPairMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
noncomputable section
theorem stable_window {B n u : ℕ} (key payload : Fin n → ℕ) (keys : ∀ i, key i < u) (values : ∀ i, payload i < B)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n) (radix : s.vars "radix"=u)
    (tags : Window s "tag" n key) (data : Window s "payload" n payload)
    (hist : u ≤ (s.arrs "hist").length) (space : n ≤ (s.arrs "sorted").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B stablePass s t (39*n+29*u+26) ∧
      Window t "sorted" n (fun j => payload ((scatterPerm key).symm j)) := by
  obtain ⟨t,run,ans⟩ := stable_native key payload keys values nf uf s len radix tags data hist space
  refine ⟨t,run,by rw [array_length run]; exact space,?_⟩
  intro j
  have inv := congrArg Fin.val ((scatterPerm key).apply_symm_apply j)
  change destination key ((scatterPerm key).symm j)=j.val at inv
  simpa only [inv] using ans ((scatterPerm key).symm j)
/-- Stable low and high passes return all source indices in order, including
indices whose key pair ties. Both passes pay for their histogram resets. -/
theorem pairs_native {B n u : ℕ} (hi lo : Fin n → ℕ) (high : ∀ i, hi i < u) (low : ∀ i, lo i < u)
    (nf : n < B) (uf : u < B) (s : Env) (len : s.vars "length"=n) (radix : s.vars "radix"=u)
    (H : Window s "high" n hi) (L : Window s "low" n lo)
    (hist : u ≤ (s.arrs "hist").length) (room : ∀ k, k∈["tag","payload","sorted"] → n ≤ (s.arrs k).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B sortPairs s t (126*n+58*u+76) ∧
      Window t "sorted" n (fun j => ((pairPerm hi lo).symm j).val) := by
  obtain ⟨a,r₁,tags⟩ := copy_range (dstName := "tag") (by decide) L (fun i => (low i).trans uf)
    len nf (room _ (by simp))
  have lena := (r₁.frame_var "length" (by decide)).trans len
  obtain ⟨b,r₂,ids⟩ := map_native "payload" Fin.val (.var "index") lena nf
    (by rw [array_length r₁]; exact room _ (by simp)) (ReadAt.index nf)
  have init := r₁.seq r₂
  obtain ⟨c,r₃,first⟩ := stable_window lo Fin.val low (fun i => i.isLt.trans nf) nf uf b
    ((init.frame_var "length" (by decide)).trans len) ((init.frame_var "radix" (by decide)).trans radix)
    (tags.copy (r₂.frame_arr _ (by decide))) ids
    (by rw [array_length init]; exact hist) (by rw [array_length init]; exact room _ (by simp))
  let E := scatterPerm lo
  let digit := fun i => hi (E.symm i)
  have upto := init.seq r₃
  have lenc := (upto.frame_var "length" (by decide)).trans len
  have orig := H.copy (upto.frame_arr "high" (by decide))
  have ref : ReadAt B "tag" c (.get "sorted" (.var "index")) (fun i => (E.symm i).val) :=
    (ReadAt.index nf).get (idx := id) first (by decide) (fun i => (E.symm i).isLt.trans nf)
  obtain ⟨d,r₄,tag₂⟩ := map_native "tag" digit _ lenc nf
    (by rw [array_length upto]; exact room _ (by simp)) (ref.get (idx := E.symm) orig (by decide) (fun i => (high _).trans uf))
  have phase := upto.seq r₄
  obtain ⟨e,r₅,src⟩ := copy_range (dstName := "payload") (by decide) (first.copy (r₄.frame_arr _ (by decide)))
    (fun i => (E.symm i).isLt.trans nf) ((phase.frame_var "length" (by decide)).trans len) nf
    (by rw [array_length phase]; exact room _ (by simp))
  have both := phase.seq r₅
  obtain ⟨f,r₆,result⟩ := stable_window digit (fun i => (E.symm i).val) (fun i => high _) (fun i => (E.symm i).isLt.trans nf)
    nf uf e ((both.frame_var "length" (by decide)).trans len) ((both.frame_var "radix" (by decide)).trans radix)
    (tag₂.copy (r₅.frame_arr _ (by decide))) src
    (by rw [array_length both]; exact hist) (by rw [array_length both]; exact room _ (by simp))
  refine ⟨f,(r₁.seq (r₂.seq (r₃.seq (r₄.seq (r₅.seq r₆))))).mono ?_,result⟩
  change 12*n+6+(11*n+6+(39*n+29*u+26+(13*n+6+(12*n+6+(39*n+29*u+26))))) ≤ _
  omega
end
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.OrdinalScan
section
namespace BackreferenceMatching.SubstringIndex
def preceding {n : ℕ} (v : Fin n → ℕ) (initial k : ℕ) :=
  if h : 0 < k ∧ k ≤ n then v ⟨k-1,by omega⟩ else initial
@[simp] theorem preceding_zero {n : ℕ} (v : Fin n → ℕ) (initial : ℕ) : preceding v initial 0=initial := by
  simp [preceding]
@[simp] theorem preceding_next {n : ℕ} (v : Fin n → ℕ) (initial : ℕ) (i : Fin n) :
    preceding v initial (i.val+1)=v i := by
  have h : 0 < i.val+1 ∧ i.val+1 ≤ n := ⟨by omega,i.isLt⟩
  simp [preceding,h]
theorem preceding_bounded {n B : ℕ} (v : Fin n → ℕ) (initial k : ℕ)
    (h : initial < B) (all : ∀ i, v i < B) : preceding v initial k < B := by
  unfold preceding; split <;> solve | apply all | exact h
theorem ordinal_scan {n : ℕ} (v : Fin n → ℕ) (ordered : Monotone v) (i : Fin n) :
    (if v i=preceding v 0 i.val then preceding (ordinal v) 1 i.val else i.val+1)=ordinal v i := by
  by_cases zero : i.val=0
  · have atZero := sorted_ordinal_at v ordered i (fun j eq _ => by omega)
    rw [zero,preceding_zero,preceding_zero] at *
    simp [atZero]
  · let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    have succ : j.val+1=i.val := by change i.val-1+1=i.val; omega
    rw [←succ,preceding_next,preceding_next,succ]
    by_cases eq : v i=v j
    · rw [if_pos eq]; exact ordinal_eq v j i eq.symm
    · rw [if_neg eq]; symm
      exact sorted_ordinal_at v ordered i (fun k h => by
        have same : k=j := Fin.ext (by change k.val=i.val-1; omega)
        simpa only [same] using Ne.symm eq)
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.RankLabelMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem choose_name {B k token prev name : ℕ} (s : Env) (one : 1 < B) (fit : k+1 < B)
    (word : token < B) (prior : prev < B) (idx : s.vars "index"=k) (cur : s.vars "token"=token)
    (old : s.vars "lastKey"=prev) (nameAt : s.vars "name"=name) :
    ∃ t, Lax808846Proofs.Reasoning.Run B chosenName s t 8 ∧ t.vars "name"=(if token=prev then name else k+1) := by
  have cond := evalB_condEq (read_scalar cur word) (read_scalar old prior)
  by_cases eq : token=prev
  · refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_true (d := .assign "name" (.add (.var "index") (.lit 1)))
      (by simpa [eq] using cond) Lax808846Proofs.Reasoning.Run.skip).mono (by decide),by simpa [eq] using nameAt⟩
  · have update := Lax808846Proofs.Reasoning.Run.assign (x := "name")
      (evalB_bin (op := .add) (read_scalar idx (by omega)) (evalB_lit one) fit)
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_false (c := .skip) (by simpa [eq] using cond) update,by simp [eq]⟩
theorem labels_native {B n : ℕ} (key : Fin n → ℕ) (E : Fin n ≃ Fin n) (sorted : Monotone fun i => key (E i))
    (nf : n < B) (one : 1 < B) (fits : ∀ i, key i < B) (s : Env) (len : s.vars "length"=n)
    (words : Window s "packed" n key) (order : Window s "sorted" n (fun i => (E i).val))
    (room : n ≤ (s.arrs "numbered").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B labelCode s t (26*n+10) ∧ Window t "numbered" n (ordinal key) := by
  let v := fun i => key (E i)
  let I (k : ℕ) (u : Env) := u.vars "index"=k ∧ u.vars "length"=n ∧
    u.vars "name"=preceding (ordinal v) 1 k ∧ u.vars "lastKey"=preceding v 0 k ∧
    Window u "packed" n key ∧ Window u "sorted" n (fun i => (E i).val) ∧ n ≤ (u.arrs "numbered").length ∧
    ∀ j : Fin n, j.val < k → (u.arrs "numbered")[(E j).val]?=some (ordinal v j)
  let base := (s.setVar "lastKey" 0).setVar "name" 1
  have initial : I 0 (base.setVar "index" 0) := ⟨by simp,by simpa [base] using len,
    by simp [base],by simp [base],words.setVar .. |>.setVar .. |>.setVar ..,
    order.setVar .. |>.setVar .. |>.setVar ..,room,fun _ lt => by omega⟩
  have item k (inside : k < n) u (h : I k u) :
      ∃ t, Lax808846Proofs.Reasoning.Run B labelBody u t 18 ∧ t.vars "index"=k ∧ I (k+1) (t.setVar "index" (k+1)) := by
    let i : Fin n := ⟨k,inside⟩
    obtain ⟨idx,length,nam,old,packed,perm,space,done⟩ := h
    have small := (E i).isLt.trans nf
    have position := evalB_get (read_scalar idx (inside.trans nf)) (perm.get i) small
    have load := Lax808846Proofs.Reasoning.Run.assign (x := "token") (evalB_get position (packed.get (E i)) (fits _))
    let a := u.setVar "token" (v i)
    obtain ⟨b,pick,newValue⟩ := choose_name (token := v i) a one (show k+1 < B by omega) (fits _)
      (preceding_bounded v 0 k (by omega) (fun j => fits _)) (by simpa [a] using idx)
      (by simp [a]) (by simpa [a] using old) (by simpa [a] using nam)
    have label : b.vars "name"=ordinal v i := newValue.trans (ordinal_scan v sorted i)
    have both := load.seq pick
    have idxb := (both.frame_var "index" (by decide)).trans idx
    have tok : b.vars "token"=v i := (pick.frame_var _ (by decide)).trans (by simp [a])
    have dest : (b.arrs "sorted")[k]?=some (E i).val := by rw [both.frame_arr _ (by decide)]; exact perm.get i
    let c := b.setArr "numbered" (E i).val (ordinal v i)
    have addr := evalB_get (read_scalar idxb (inside.trans nf)) dest small
    have bound : (E i).val < (b.arrs "numbered").length := by rw [array_length both]; exact (E i).isLt.trans_le space
    have store := Lax808846Proofs.Reasoning.Run.store (a := "numbered") addr (read_scalar label ((ordinal_bound v i).trans_lt nf)) bound
    have finish := Lax808846Proofs.Reasoning.Run.assign (x := "lastKey") (read_scalar (show c.vars "token"=v i from tok) (fits _))
    let t := c.setVar "lastKey" (v i)
    have run : Lax808846Proofs.Reasoning.Run B labelBody u t 18 := load.seq (pick.seq (store.seq finish))
    have num : t.arrs "numbered"=(u.arrs "numbered").set (E i).val (ordinal v i) := by
      simp [t,c,Env.setArr,both.frame_arr "numbered" (by decide)]
    refine ⟨t,run,(run.frame_var "index" (by decide)).trans idx,by simp,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using (run.frame_var "length" (by decide)).trans length
    · change t.vars "name"=preceding (ordinal v) 1 (i.val+1)
      simpa [t,c] using label
    · change t.vars "lastKey"=preceding v 0 (i.val+1)
      simp [t]
    · exact (packed.copy (run.frame_arr _ (by decide))).setVar .. 
    · exact (perm.copy (run.frame_arr _ (by decide))).setVar ..
    · change n ≤ (t.arrs "numbered").length; rwa [array_length run]
    · intro j lt
      change (t.arrs "numbered")[(E j).val]?=_
      rw [num]
      by_cases eq : i=j
      · subst j; exact List.getElem?_set_self ((E i).isLt.trans_le space)
      · have dif : (E i).val≠(E j).val := fun e => eq (E.injective (Fin.ext e))
        rw [List.getElem?_set_ne dif]
        exact done _ (by have ne : j.val≠k := fun e => eq (Fin.ext e.symm); omega)
  obtain ⟨t,loop,final⟩ := for_range "index" "length" labelBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item base initial
  have r₁ := Lax808846Proofs.Reasoning.Run.assign (x := "lastKey") (evalB_lit (σ := s) (by omega : 0 < B))
  have r₂ := Lax808846Proofs.Reasoning.Run.assign (x := "name") (evalB_lit (σ := s.setVar "lastKey" 0) one)
  have run := r₁.seq (r₂.seq loop)
  refine ⟨t,run.mono (by change 2+(2+(26*n+6)) ≤ _; omega),by rw [array_length run]; exact room,?_⟩
  intro i
  have got := final.2.2.2.2.2.2.2 (E.symm i) (E.symm i).isLt
  rw [ordinal_permute key E,E.apply_symm_apply] at got
  exact got
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixRankMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- The bounded machine computes one full row of prefix ranks from the preceding row. -/
theorem double_native {B q : ℕ} (w : List (Fin q)) (k : ℕ) (s : Env)
    (nf : w.length < B) (sumfit : w.length+2^k < B) (uf : radixBase w < B) (packfit : radixBase w*radixBase w < B)
    (one : 1 < B) (len : s.vars "length"=w.length) (radix : s.vars "radix"=radixBase w)
    (span : s.vars "span"=2^k) (prev : Window s "numbered" w.length (ranks w k))
    (extra : w.length < (s.arrs "numbered").length) (hist : radixBase w ≤ (s.arrs "hist").length)
    (space : ∀ a, a∈["high","low","packed","tag","payload","sorted"] → w.length ≤ (s.arrs a).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B doubleRow s t (199*w.length+58*radixBase w+107) ∧
      Window t "numbered" w.length (ranks w (k+1)) := by
  let n := w.length
  let u := radixBase w
  let hi := ranks w k
  let lo := fun i : Fin n => rankAt hi (i.val+2^k)
  let key := fun i : Fin n => hi i*u+lo i
  have high (i : Fin n) : hi i < u := by
    have ok : i.val < w.length := i.isLt
    simpa only [rankAt,dif_pos ok] using rank_bounded w k i.val
  have low (i : Fin n) : lo i < u := rank_bounded w k _
  have full (i : Fin n) : key i < B := by
    have sep := Nat.mul_le_mul_right u (high i)
    rw [Nat.succ_mul] at sep
    have last := low i
    change hi i*u+lo i < B; change u*u < B at packfit; omega
  obtain ⟨a,make,upper,lower,packed⟩ := keys_native hi high s nf uf sumfit packfit len span radix prev extra
    (fun z hz => space z (by simp only [List.mem_cons,List.mem_singleton] at hz ⊢; tauto))
  obtain ⟨b,sort,order⟩ := pairs_native hi lo high low nf uf a ((make.frame_var "length" (by decide)).trans len)
    ((make.frame_var "radix" (by decide)).trans radix) upper lower (by rw [array_length make]; exact hist)
    (fun z hz => by rw [array_length make]; apply space; simp only [List.mem_cons,List.mem_singleton] at hz ⊢; tauto)
  let E := (pairPerm hi lo).symm
  have init := make.seq sort
  obtain ⟨c,label,next⟩ := labels_native key E (sorted_pair hi lo u low) nf one full b
    ((init.frame_var "length" (by decide)).trans len) (packed.copy (sort.frame_arr _ (by decide))) order
    (by rw [array_length init]; exact extra.le)
  refine ⟨c,(make.seq (sort.seq label)).mono ?_,next⟩
  change 47*n+21+(126*n+58*u+76+(26*n+10)) ≤ 199*n+58*u+107
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RankHistory
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def History {q : ℕ} (s : Env) (w : List (Fin q)) (rows : ℕ) : Prop :=
  ∀ k, k < rows → ∀ i : Fin w.length, (s.arrs "history")[k*w.length+i.val]?=some (ranks w k i)
theorem History.copy {q : ℕ} {s t : Env} {w : List (Fin q)} {k : ℕ} (p : History s w k)
    (same : t.arrs "history"=s.arrs "history") : History t w k := by
  intro j hj i; rw [same]; exact p j hj i
theorem archive_native {B q : ℕ} (w : List (Fin q)) (k : ℕ) (s : Env) (nf : w.length < B)
    (len : s.vars "length"=w.length) (row : s.vars "rowStart"=k*w.length) (rf : (k+1)*w.length < B)
    (uf : radixBase w < B) (previous : History s w k) (src : Window s "numbered" w.length (ranks w k))
    (room : (k+1)*w.length ≤ (s.arrs "history").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B archiveRow s t (14*w.length+6) ∧ History t w (k+1) := by
  have slots : k*w.length+w.length < B := by simpa only [Nat.succ_mul] using rf
  have rest : k*w.length+w.length ≤ (s.arrs "history").length := by simpa only [Nat.succ_mul] using room
  have base := ReadAt.scalar (B := B) (n := w.length) (dst := "history") "rowStart" (k*w.length)
    (by decide) row (by omega)
  have addr := ReadAt.bin .add base (ReadAt.index nf) (fun i => by change k*w.length+i.val < B; have := i.isLt; omega)
  have value := (ReadAt.index (dst := "history") nf).get (idx := id) src (by decide) (fun i => by
    have low := rank_bounded w k i.val
    simp only [rankAt,dif_pos i.isLt] at low
    exact low.trans uf)
  obtain ⟨t,run,cells,frame⟩ := tabulate_native "history" _ _ s (fun i : Fin w.length => k*w.length+i.val)
    (ranks w k) len nf (fun i => by have := i.isLt; omega)
    (fun i j h => Fin.ext (Nat.add_left_cancel h)) (fun i t h eq => ⟨addr i t h eq,value i t h eq⟩)
  refine ⟨t,run,?_⟩
  intro j hj i
  by_cases eq : k=j
  · subst j; exact cells i
  · have lt : j < k := by omega
    rw [frame]
    · exact previous j lt i
    · intro m
      have sep := Nat.mul_le_mul_right w.length lt
      rw [Nat.succ_mul] at sep
      have stop := i.isLt
      omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.DoublingMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
structure Space (s : Env) (n u rows : ℕ) : Prop where
  numbered : n < (s.arrs "numbered").length
  histogram : u ≤ (s.arrs "hist").length
  aux : ∀ a, a∈["high","low","packed","tag","payload","sorted"] → n ≤ (s.arrs a).length
  history : rows*n ≤ (s.arrs "history").length
theorem Space.after {B K n u depth : ℕ} {c : Com} {s t : Env} (room : Space s n u depth)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) : Space t n u depth :=
  ⟨by rw [array_length run]; exact room.numbered,by rw [array_length run]; exact room.histogram,
    fun a h => by rw [array_length run]; exact room.aux a h,by rw [array_length run]; exact room.history⟩
theorem Space.setVar {s : Env} {n u depth : ℕ} (room : Space s n u depth) (x : String) (i : ℕ) :
    Space (s.setVar x i) n u depth := ⟨room.numbered,room.histogram,room.aux,room.history⟩
theorem levels_native {B q : ℕ} (w : List (Fin q)) (rounds : ℕ) (s : Env) (nf : w.length < B)
    (uf : radixBase w < B) (one : 1 < B) (uf2 : radixBase w*radixBase w < B)
    (rf : rounds < B) (bank : (rounds+1)*w.length < B) (jump : w.length+2^rounds < B)
    (len : s.vars "length"=w.length) (radix : s.vars "radix"=radixBase w)
    (size : s.vars "rounds"=rounds) (first : s.vars "rowStart"=0) (span : s.vars "span"=1)
    (space : Space s w.length (radixBase w) (rounds+1)) (history : History s w 1)
    (base : Window s "numbered" w.length (ranks w 0)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B buildLevels s t
      ((213*w.length+58*radixBase w+129)*rounds+6) ∧
      History t w (rounds+1) ∧ Window t "numbered" w.length (ranks w rounds) := by
  let n := w.length
  let u := radixBase w
  let I (k : ℕ) (t : Env) := t.vars "level"=k ∧ t.vars "rounds"=rounds ∧
    t.vars "length"=n ∧ t.vars "radix"=u ∧ t.vars "rowStart"=k*n ∧ t.vars "span"=2^k ∧
    Space t n u (rounds+1) ∧ History t w (k+1) ∧ Window t "numbered" n (ranks w k)
  have init : I 0 (s.setVar "level" 0) := ⟨by simp,by simpa using size,by simpa [n] using len,
    by simpa [u] using radix,by simpa using first,by simpa using span,space.setVar ..,
    history.copy rfl,base.setVar ..⟩
  have item k (lt : k < rounds) t (inv : I k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B levelBody t z (213*n+58*u+121) ∧
        z.vars "level"=k ∧ I (k+1) (z.setVar "level" (k+1)) := by
    obtain ⟨level,round,tn,tu,off,step,room,old,names⟩ := inv
    have exp : 2^(k+1) ≤ 2^rounds := Nat.pow_le_pow_right (by decide) lt
    have double : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    have reach : (k+1+1)*n ≤ (rounds+1)*n := Nat.mul_le_mul_right n (by omega)
    have fit : (k+1+1)*n < B := reach.trans_lt bank
    obtain ⟨a,sorted,newNames⟩ := double_native w k t nf (by rw [double] at exp; omega) uf uf2 one tn tu step
      names room.numbered room.histogram room.aux
    have now := (sorted.frame_var "rowStart" (by decide)).trans off
    have ln := (sorted.frame_var "length" (by decide)).trans tn
    have addFit : k*n+n < B := by rw [Nat.succ_mul,Nat.succ_mul] at fit; omega
    have advanceRow := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_bin (op := .add)
      (read_scalar now (by omega)) (read_scalar ln nf) addFit)
    let b := a.setVar "rowStart" (k*n+n)
    have prefixRun := sorted.seq advanceRow
    have start : b.vars "rowStart"=(k+1)*n := by simp [b,Nat.succ_mul]
    obtain ⟨c,save,all⟩ := archive_native w (k+1) b nf ((prefixRun.frame_var "length" (by decide)).trans tn)
      start fit uf (old.copy (prefixRun.frame_arr _ (by decide))) (newNames.setVar ..)
      (reach.trans ((room.after prefixRun).history))
    have archived := prefixRun.seq save
    have current := (archived.frame_var "span" (by decide)).trans step
    have expFit : 2^k+2^k < B := by rw [double] at exp; omega
    have e := read_scalar current (show 2^k < B by omega)
    have grow := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_bin (op := .add) e e expFit)
    let z := c.setVar "span" (2^k+2^k)
    have run := sorted.seq (advanceRow.seq (save.seq grow))
    have bound : Lax808846Proofs.Reasoning.Run B levelBody t z (213*n+58*u+121) :=
      run.mono (by change 199*n+58*u+107+(4+(14*n+6+4)) ≤ _; omega)
    refine ⟨z,bound,(bound.frame_var _ (by decide)).trans level,by simp,?_,?_,?_,?_,?_,
      (room.after bound).setVar ..,all.copy rfl,?_⟩
    · simpa using (bound.frame_var "rounds" (by decide)).trans round
    · simpa using (bound.frame_var "length" (by decide)).trans tn
    · simpa using (bound.frame_var "radix" (by decide)).trans tu
    · simpa [z] using (save.frame_var "rowStart" (by decide)).trans start
    · simp [z,double]
    · exact ((newNames.setVar "rowStart" (k*n+n)).copy (save.frame_arr _ (by decide))).setVar "span" _ |>.setVar "level" _
  obtain ⟨t,run,final⟩ := for_range "level" "rounds" levelBody I rf (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run.mono (by rw [show 213*n+58*u+121+8=213*n+58*u+129 by omega]),final.2.2.2.2.2.2.2⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixInitialization
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem setup_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (uf : radixBase w < B) (fit : w.length.log2+1 < B) (one : 1 < B)
    (logs : (s.arrs "logs")[w.length]?=some w.length.log2) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (rankSetup q) s t 13 ∧
      t.vars "radix"=radixBase w ∧ t.vars "rounds"=w.length.log2+1 ∧ t.vars "span"=1 ∧ t.vars "rowStart"=0 := by
  have nsmall : w.length < B := by unfold radixBase at uf; omega
  have add := evalB_bin (op := .add) (read_scalar len nsmall) (evalB_lit (show q+1 < B by unfold radixBase at uf; omega))
    (show w.length+(q+1) < B by unfold radixBase at uf; omega)
  have header := Lax808846Proofs.Reasoning.Run.assign (x := "radix") add
  let a := s.setVar "radix" (w.length+(q+1))
  have lengthA : a.vars "length"=w.length := by simpa [a] using len
  have log := evalB_get (read_scalar lengthA nsmall) (show (a.arrs "logs")[w.length]?=some w.length.log2 from logs) (by omega)
  have count := Lax808846Proofs.Reasoning.Run.assign (x := "rounds") (evalB_bin (op := .add) log (evalB_lit one) fit)
  let b := a.setVar "rounds" (w.length.log2+1)
  have span := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_lit (σ := b) one)
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_lit (σ := b.setVar "span" 1) (by omega : 0 < B))
  refine ⟨_,header.seq (count.seq (span.seq reset)),?_,?_,?_,?_⟩ <;> simp [b,a,radixBase] <;> omega
theorem first_row_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (uf : radixBase w < B) (addr : s.vars "rowStart"=0) (nf : w.length < B) (one : 1 < B)
    (data : Window s "letters" w.length (fun i => (w[i.val]).val))
    (dest : w.length ≤ (s.arrs "numbered").length) (bank : w.length ≤ (s.arrs "history").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (.seq firstRow archiveRow) s t (28*w.length+12) ∧
      Window t "numbered" w.length (ranks w 0) ∧ History t w 1 := by
  have fits (i : Fin w.length) : w[i.val].val+1 < B := by
    have lit := w[i.val].isLt
    unfold radixBase at uf
    omega
  have raw := (ReadAt.index (dst := "numbered") nf).get (idx := id) data (by decide) (fun i => by change w[i.val].val < B; have := fits i; omega)
  have word := ReadAt.bin .add raw (ReadAt.lit 1 one) fits
  obtain ⟨a,fill,orig⟩ := map_native "numbered" (ranks w 0) _ len nf dest word
  obtain ⟨t,save,valid⟩ := archive_native w 0 a nf ((fill.frame_var "length" (by decide)).trans len)
    (by simpa only [Nat.zero_mul] using (fill.frame_var "rowStart" (by decide)).trans addr)
    (by simpa using nf) uf (fun _ h => by omega) orig (by rw [array_length fill]; simpa using bank)
  exact ⟨t,(fill.seq save).mono (by change 14*w.length+6+(14*w.length+6) ≤ _; omega),
    orig.copy (save.frame_arr _ (by decide)),valid⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.LCEComparison
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem eval_name {B q : ℕ} (w : List (Fin q)) (s : Env) (k : ℕ) (x : String) (i : Fin w.length)
    (len : s.vars "length"=w.length) (level : s.vars "probeLevel"=k) (p : s.vars x=i.val)
    (nf : w.length < B) (kf : k < B) (uf : radixBase w < B) (room : (k+1)*w.length < B) (past : History s w (k+1)) :
    (nameAt x).evalB B s=some (ranks w k i) := by
  rw [Nat.succ_mul] at room
  have mul := evalB_bin (op := .mul) (read_scalar level kf) (read_scalar len nf) (show k*w.length < B by omega)
  have addr := evalB_bin (op := .add) mul (read_scalar p (i.isLt.trans nf)) (show k*w.length+i.val < B by have := i.isLt; omega)
  have bit := rank_bounded w k i.val
  simp only [rankAt,dif_pos i.isLt] at bit
  exact evalB_get addr (past k (by omega) i) (bit.trans uf)
theorem compare_native {B q : ℕ} (w : List (Fin q)) (s : Env) (k i j a : ℕ)
    (len : s.vars "length"=w.length) (level : s.vars "probeLevel"=k) (left : s.vars "posI"=i)
    (right : s.vars "posJ"=j) (extent : s.vars "extent"=a) (block : s.vars "block"=2^k)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (ha : a ≤ w.length)
    (kf : k < B) (limit : w.length+2^k < B) (uf : radixBase w < B) (room : (k+1)*w.length < B)
    (past : History s w (k+1)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B compareBlock s t 30 ∧
      t.vars "extent"=a+(if dyadicEqual w k i j then 2^k else 0) := by
  have scale : 0 < 2^k := by positivity
  have nf : w.length < B := by omega
  have useN := read_scalar len nf
  have d := read_scalar block (show 2^k < B by omega)
  have il := evalB_bin (op := .add) (read_scalar left (by omega)) d (show i+2^k < B by omega)
  have jr := evalB_bin (op := .add) (read_scalar right (by omega)) d (show j+2^k < B by omega)
  have c₁ := evalB_condLt useN il
  have c₂ := evalB_condLt useN jr
  let outside (v : String) := Cond.lt (.var "length") (.add (.var v) (.var "block"))
  change (outside "posI").evalB B s=some (decide (w.length < i+2^k)) at c₁
  change (outside "posJ").evalB B s=some (decide (w.length < j+2^k)) at c₂
  by_cases l : w.length < i+2^k
  · have h : ¬i+2^k ≤ w.length := by omega
    refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_true (b := outside "posI") (d := .ite (outside "posJ") .skip takeIfEqual)
      (by simpa only [l,decide_true,decide_false] using c₁) Lax808846Proofs.Reasoning.Run.skip).mono (by decide),?_⟩
    simpa [dyadicEqual,h] using extent
  · by_cases r : w.length < j+2^k
    · have h : ¬j+2^k ≤ w.length := by omega
      have skip := Lax808846Proofs.Reasoning.Run.ite_true (b := outside "posJ") (d := takeIfEqual) (by simpa only [r,decide_true,decide_false] using c₂) Lax808846Proofs.Reasoning.Run.skip
      refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_false (b := outside "posI") (c := .skip) (by simpa only [l,decide_true,decide_false] using c₁) skip).mono (by decide),?_⟩
      simpa [dyadicEqual,h] using extent
    · let x : Fin w.length := ⟨i,by omega⟩
      let y : Fin w.length := ⟨j,by omega⟩
      have eq := evalB_condEq (eval_name w s k "posI" x len level left nf kf uf room past)
        (eval_name w s k "posJ" y len level right nf kf uf room past)
      have query : dyadicEqual w k i j=decide (ranks w k x=ranks w k y) := by
        simp [dyadicEqual,rankAt,show i+2^k ≤ w.length by omega,show j+2^k ≤ w.length by omega,x,y,
          show i < w.length by omega,show j < w.length by omega]
      have test : ∃ t, Lax808846Proofs.Reasoning.Run B takeIfEqual s t 18 ∧
          t.vars "extent"=a+(if dyadicEqual w k i j then 2^k else 0) := by
        by_cases same : ranks w k x=ranks w k y
        · have add := Lax808846Proofs.Reasoning.Run.assign (x := "extent")
            (evalB_bin (op := .add) (read_scalar extent (by omega)) d (show a+2^k < B by omega))
          exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_true (b := .eq (nameAt "posI") (nameAt "posJ")) (d := .skip) (eq.trans (congrArg some (by simp [same]))) add,by simp [query,same]⟩
        · refine ⟨s,(Lax808846Proofs.Reasoning.Run.ite_false (b := .eq (nameAt "posI") (nameAt "posJ")) (c := .assign "extent" (.add (.var "extent") (.var "block")))
            (eq.trans (congrArg some (by simp [same]))) Lax808846Proofs.Reasoning.Run.skip).mono (by decide),?_⟩
          simpa [query,same] using extent
      obtain ⟨t,checked,value⟩ := test
      exact ⟨t,Lax808846Proofs.Reasoning.Run.ite_false (b := outside "posI") (c := .skip) (by simpa only [l,decide_true,decide_false] using c₁)
        (Lax808846Proofs.Reasoning.Run.ite_false (b := outside "posJ") (c := .skip) (by simpa only [r,decide_true,decide_false] using c₂) checked),value⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.LCEIteration
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem prepare_native {B R k i j a : ℕ} (s : Env) (lt : k < R) (rf : R < B) (one : 1 < B)
    (idx : s.vars "probe"=k) (limit : s.vars "rounds"=R) (l : s.vars "queryI"=i)
    (r : s.vars "queryJ"=j) (extent : s.vars "extent"=a)
    (left : i+a < B) (right : j+a < B) (powerFit : 2^R < B) (powers : Window s "powers" R (fun t => 2^t.val)) :
    let h := R-(k+1)
    ∃ t, Lax808846Proofs.Reasoning.Run B prepareLevel s t 17 ∧ t.vars "probeLevel"=h ∧ t.vars "block"=2^h ∧
      t.vars "posI"=i+a ∧ t.vars "posJ"=j+a := by
  intro h
  have hlt : h < R := by dsimp [h]; omega
  have sub := evalB_bin (op := .sub) (read_scalar limit rf) (evalB_lit one) (show R-1 < B by omega)
  have subtract := evalB_bin (op := .sub) sub (read_scalar idx (lt.trans rf)) (show R-1-k < B by omega)
  have lvl : R-1-k=h := by dsimp [h]; omega
  have doLevel := Lax808846Proofs.Reasoning.Run.assign (x := "probeLevel") subtract
  let v := s.setVar "probeLevel" (R-1-k)
  have hv : v.vars "probeLevel"=h := by simp [v,lvl]
  have hf : 2^h < B := (Nat.pow_le_pow_right (by decide) hlt.le).trans_lt powerFit
  have entry : (v.arrs "powers")[h]?=some (2^h) := powers.get ⟨h,hlt⟩
  have block := Lax808846Proofs.Reasoning.Run.assign (x := "block") (evalB_get (read_scalar hv (hlt.trans rf)) entry hf)
  let b := v.setVar "block" (2^h)
  have sumI := evalB_bin (op := .add) (read_scalar (show b.vars "queryI"=i by simpa [b,v] using l) (by omega))
    (read_scalar (show b.vars "extent"=a by simpa [b,v] using extent) (by omega)) left
  have goI := Lax808846Proofs.Reasoning.Run.assign (x := "posI") sumI
  let c := b.setVar "posI" (i+a)
  have sumJ := evalB_bin (op := .add) (read_scalar (show c.vars "queryJ"=j by simpa [c,b,v] using r) (by omega))
    (read_scalar (show c.vars "extent"=a by simpa [c,b,v] using extent) (by omega)) right
  have goJ := Lax808846Proofs.Reasoning.Run.assign (x := "posJ") sumJ
  exact ⟨_,doLevel.seq (block.seq (goI.seq goJ)),by simp [c,b,v,lvl],by simp [c,b],by simp [c],by simp⟩
private theorem greedy_step {q : ℕ} (w : List (Fin q)) (i j a h : ℕ) (valid : Common w i j a) :
    let query := dyadicEqual w
    let d := if query h (i+a) (j+a) then 2^h else 0
    Common w i j (a+d) ∧
      a+d+extend query h (i+(a+d)) (j+(a+d))=a+extend query (h+1) (i+a) (j+a) := by
  intro Q d
  by_cases yes : Q h (i+a) (j+a)=true
  · have same := (dyadic_equal w h (i+a) (j+a)).mp yes
    simp only [d,if_pos yes,extend,yes,if_true]
    exact ⟨(common_add w i j a _).mpr ⟨valid,same⟩,by simp [Nat.add_assoc]⟩
  · simpa [d,extend,yes] using valid
theorem extension_native {B q R : ℕ} (w : List (Fin q)) (i j : ℕ) (s : Env)
    (len : s.vars "length"=w.length) (rounds : s.vars "rounds"=R) (qi : s.vars "queryI"=i) (qj : s.vars "queryJ"=j)
    (hi : i ≤ w.length) (hj : j ≤ w.length) (rf : R < B) (one : 1 < B)
    (width : w.length+2^R < B) (uf : radixBase w < B) (bank : R*w.length < B)
    (data : History s w R) (powers : Window s "powers" R (fun t => 2^t.val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B extendCode s t (55*R+8) ∧
      t.vars "extent"=extend (dyadicEqual w) R i j := by
  let eqAt := dyadicEqual w
  let P k (t : Env) := t.vars "probe"=k ∧ t.vars "rounds"=R ∧ t.vars "length"=w.length ∧
    t.vars "queryI"=i ∧ t.vars "queryJ"=j ∧ History t w R ∧ Window t "powers" R (fun a => 2^a.val) ∧
    ∃ a, t.vars "extent"=a ∧ Common w i j a ∧ a+extend eqAt (R-k) (i+a) (j+a)=extend eqAt R i j
  let base := s.setVar "extent" 0
  have init : P 0 (base.setVar "probe" 0) := ⟨by simp,by simpa [base] using rounds,by simpa [base] using len,
    by simpa [base] using qi,by simpa [base] using qj,data.copy rfl,powers.setVar .. |>.setVar ..,
    0,by simp [base],⟨by simpa using hi,by simpa using hj,by simp [SubstringIndex.slice]⟩,by simp⟩
  have item k (lt : k < R) t (inv : P k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B extendBody t z 47 ∧ z.vars "probe"=k ∧ P (k+1) (z.setVar "probe" (k+1)) := by
    obtain ⟨idx,cap,tn,left,right,all,table,a,extent,matched,remainder⟩ := inv
    let h := R-(k+1)
    have hlt : h < R := by dsimp [h]; omega
    have ia := matched.1
    have ja := matched.2.1
    have positive : 0 < 2^R := by positivity
    obtain ⟨v,prep,lv,bv,iv,jv⟩ := prepare_native t lt rf one idx cap left right extent
      (by omega) (by omega) (by omega) table
    have saved := all.copy (prep.frame_arr _ (by decide))
    have localRoom : (h+1)*w.length < B := (Nat.mul_le_mul_right _ hlt).trans_lt bank
    have smallStep : 2^h ≤ 2^R := Nat.pow_le_pow_right (by decide) hlt.le
    obtain ⟨z,cmp,value⟩ := compare_native w v h (i+a) (j+a) a ((prep.frame_var "length" (by decide)).trans tn)
      lv iv jv ((prep.frame_var "extent" (by decide)).trans extent) bv ia ja (by omega) (hlt.trans rf)
      (by omega) uf localRoom (fun r hr => saved r (by omega))
    have step := greedy_step w i j a h matched
    let d := if eqAt h (i+a) (j+a) then 2^h else 0
    have run : Lax808846Proofs.Reasoning.Run B extendBody t z 47 := prep.seq cmp
    refine ⟨z,run,(run.frame_var "probe" (by decide)).trans idx,by simp,?_,?_,?_,?_,?_,?_,a+d,?_,step.1,?_⟩
    · simpa using (run.frame_var "rounds" (by decide)).trans cap
    · simpa using (run.frame_var "length" (by decide)).trans tn
    · simpa using (run.frame_var "queryI" (by decide)).trans left
    · simpa using (run.frame_var "queryJ" (by decide)).trans right
    · exact all.copy (run.frame_arr _ (by decide))
    · exact (table.copy (run.frame_arr _ (by decide))).setVar ..
    · simpa using value
    · have levels : h+1=R-k := by dsimp [h]; omega
      exact step.2.trans (by rw [levels]; exact remainder)
  obtain ⟨t,run,final⟩ := for_range "probe" "rounds" extendBody P rf (fun _ _ h => ⟨h.1,h.2.1⟩) item base init
  obtain ⟨a,extent,_,last⟩ := final.2.2.2.2.2.2.2
  have initRun := Lax808846Proofs.Reasoning.Run.assign (x := "extent") (evalB_lit (σ := s) (by omega : 0 < B))
  exact ⟨t,(initRun.seq run).mono (by change 2+(55*R+6) ≤ _; omega),extent.trans (by simpa [extend] using last)⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixPermutationMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
/-- Invert the final rank permutation in one scatter, including the empty
suffix at rank zero. No search for inverse images occurs in the machine. -/
theorem inverse_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length+1)
    (cap : w.length+1 < B) (order : Window s "numbered" (w.length+1) (fun i => (suffixRank w i).val))
    (space : w.length+1 ≤ (s.arrs "starts").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B invertRanks s t (12*(w.length+1)+6) ∧
      Window t "starts" (w.length+1) (fun i => (suffixOrdering w i).val) := by
  let E := Equiv.ofBijective (suffixRank w) (suffix_permutation w)
  have rd := (ReadAt.index (dst := "starts") cap).get (idx := id) order (by decide) (fun i => (suffixRank w i).isLt.trans cap)
  obtain ⟨t,run,put,_⟩ := tabulate_native "starts" _ (.var "index") s (fun i => (suffixRank w i).val)
    Fin.val len cap (fun i => (suffixRank w i).isLt.trans_le space)
    (fun i j eq => (suffix_permutation w).1 (Fin.ext eq))
    (fun i t pos same => ⟨rd i t pos same,ReadAt.index cap i t pos same⟩)
  refine ⟨t,run,by rw [array_length run]; exact space,?_⟩
  intro i
  have eq : suffixRank w (suffixOrdering w i)=i := E.apply_symm_apply i
  simpa only [eq] using put (suffixOrdering w i)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.HeightMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
private theorem ordered_at {q : ℕ} (w : List (Fin q)) (s : Env) (r : ℕ) (fit : r ≤ w.length)
    (order : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val)) :
    (s.arrs "starts")[r]?=some (startAt w r) := by
  simpa only [startAt,dif_pos fit] using order.get ⟨r,by omega⟩
private theorem read_adjacent {B q : ℕ} (w : List (Fin q)) (r : ℕ) (s : Env) (idx : s.vars "index"=r)
    (small : r < w.length) (nf : w.length < B) (one : 1 < B) (order : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B readAdjacent s t 8 ∧ t.vars "queryI"=startAt w r ∧ t.vars "queryJ"=startAt w (r+1) := by
  have rd := read_scalar idx (small.trans nf)
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "queryI")
    (evalB_get rd (ordered_at w s r small.le order) ((start_fits ..).trans_lt nf))
  let a := s.setVar "queryI" (startAt w r)
  have plus := evalB_bin (op := .add) (read_scalar (show a.vars "index"=r by simpa [a] using idx) (small.trans nf))
    (evalB_lit one) (show r+1 < B by omega)
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "queryJ")
    (evalB_get plus (ordered_at w a (r+1) small (order.setVar ..)) ((start_fits ..).trans_lt nf))
  exact ⟨_,first.seq second,by simp [a],by simp⟩
theorem heights_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (rounds : s.vars "rounds"=w.length.log2+1) (start : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val))
    (data : History s w (w.length.log2+1)) (power : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (nf : w.length < B) (rf : w.length.log2+1 < B) (one : 1 < B) (width : w.length+2^(w.length.log2+1) < B)
    (uf : radixBase w < B) (bank : (w.length.log2+1)*w.length < B) (space : w.length ≤ (s.arrs "heights").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B heightCode s t ((55*(w.length.log2+1)+27)*w.length+6) ∧
      Window t "heights" w.length (fun i => heightAt w i.val) := by
  let R := w.length.log2+1
  let I k (v : Env) := v.vars "index"=k ∧ v.vars "length"=w.length ∧ v.vars "rounds"=R ∧
    Window v "starts" (w.length+1) (fun i => (suffixOrdering w i).val) ∧
    History v w R ∧ Window v "powers" R (fun i => 2^i.val) ∧ w.length ≤ (v.arrs "heights").length ∧
    ∀ j, j < k → (v.arrs "heights")[j]?=some (heightAt w j)
  have init : I 0 (s.setVar "index" 0) := ⟨by simp,by simpa using len,by simpa [R] using rounds,
    start.setVar ..,data.copy rfl,power.setVar ..,space,fun _ h => by omega⟩
  have item k (lt : k < w.length) v (inv : I k v) : ∃ z, Lax808846Proofs.Reasoning.Run B heightBody v z (55*R+19) ∧
      z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    obtain ⟨ix,ln,rs,order,archive,paths,capacity,old⟩ := inv
    obtain ⟨a,load,i,j⟩ := read_adjacent w k v ix lt nf one order
    obtain ⟨b,extend,extent⟩ := extension_native w _ _ a ((load.frame_var "length" (by decide)).trans ln)
      ((load.frame_var "rounds" (by decide)).trans rs) i j (start_fits ..) (start_fits ..) rf one
      width uf bank (archive.copy (load.frame_arr _ (by decide))) (paths.copy (load.frame_arr _ (by decide)))
    have both := load.seq extend
    have e : b.vars "extent"=heightAt w k := extent
    have hbound := (heights_ok w k (heightAt w k)).mp (le_refl _)
    have eb : heightAt w k < B := by have := hbound.1; omega
    have idxb := (both.frame_var "index" (by decide)).trans ix
    have room : k < (b.arrs "heights").length := by rw [array_length both]; exact lt.trans_le capacity
    have write := Lax808846Proofs.Reasoning.Run.store (a := "heights") (read_scalar idxb (lt.trans nf)) (read_scalar e eb) room
    let z := b.setArr "heights" k (heightAt w k)
    have run : Lax808846Proofs.Reasoning.Run B heightBody v z (55*R+19) :=
      (load.seq (extend.seq write)).mono (by change 8+(55*R+8+3) ≤ _; omega)
    refine ⟨z,run,(run.frame_var "index" (by decide)).trans ix,by simp,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa using (run.frame_var "length" (by decide)).trans ln
    · simpa using (run.frame_var "rounds" (by decide)).trans rs
    · exact (order.copy (run.frame_arr _ (by decide))).setVar ..
    · exact archive.copy (run.frame_arr "history" (by decide))
    · exact (paths.copy (run.frame_arr _ (by decide))).setVar ..
    · change w.length ≤ (z.arrs "heights").length; rwa [array_length run]
    · intro j hj
      change (z.arrs "heights")[j]?=_
      have arr : z.arrs "heights"=(v.arrs "heights").set k (heightAt w k) := by
        simp [z,Env.setArr,both.frame_arr "heights" (by decide)]
      rw [arr]
      by_cases eq : k=j
      · subst j; exact List.getElem?_set_self (lt.trans_le capacity)
      · rw [List.getElem?_set_ne eq]; exact old j (by omega)
  obtain ⟨t,run,res⟩ := for_range "index" "length" heightBody I nf (fun _ _ h => ⟨h.1,h.2.1⟩) item s init
  exact ⟨t,run.mono (by rw [show 55*R+19+8=55*R+27 by omega]),by rw [array_length run]; exact space,
    fun i => res.2.2.2.2.2.2.2 i.val i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixPreprocessing
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem invert_all {B q : ℕ} (w : List (Fin q)) (s : Env) (nf : w.length+1 < B)
    (len : s.vars "length"=w.length) (src : Window s "numbered" w.length (ranks w (w.length.log2+1)))
    (room : w.length < (s.arrs "numbered").length) (dest : w.length+1 ≤ (s.arrs "starts").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B invertAll s t (12*w.length+29) ∧ t.vars "length"=w.length ∧
      Window t "starts" (w.length+1) (fun i => (suffixOrdering w i).val) ∧
      Window t "numbered" (w.length+1) (fun i => (suffixRank w i).val) := by
  obtain ⟨a,zero,ranks⟩ := sentinel_native _ s (by omega : w.length < B) len src room
  have ln := (zero.frame_var "length" (by decide)).trans len
  have step := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .add)
    (read_scalar ln (by omega)) (evalB_lit (by omega : 1 < B)) nf)
  let d := a.setVar "length" (w.length+1)
  have ids : Window d "numbered" (w.length+1) (fun i => (suffixRank w i).val) := ranks.setVar ..
  obtain ⟨b,scatter,ordering⟩ := inverse_native w d (by simp [d]) nf ids (by change w.length+1 ≤ (a.arrs "starts").length; rw [array_length zero]; exact dest)
  have inb := (scatter.frame_var "length" (by decide)).trans (show d.vars "length"=w.length+1 by simp [d])
  have reset := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .sub)
    (read_scalar inb nf) (evalB_lit (by omega : 1 < B)) (show w.length+1-1 < B by omega))
  refine ⟨_,(zero.seq (step.seq (scatter.seq reset))).mono ?_,by simp,ordering.setVar ..,
    (ids.copy (scatter.frame_arr _ (by decide))).setVar ..⟩
  change 3+(4+(12*(w.length+1)+6+4)) ≤ _; omega
theorem suffix_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (nf : w.length+1 < B) (uf : radixBase w < B) (uf2 : radixBase w*radixBase w < B)
    (rf : w.length.log2+1 < B) (bank : ((w.length.log2+1)+1)*w.length < B) (jump : w.length+2^(w.length.log2+1) < B)
    (chars : Window s "letters" w.length (fun i => w[i.val].val))
    (logs : (s.arrs "logs")[w.length]?=some w.length.log2)
    (pows : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (space : Space s w.length (radixBase w) (w.length.log2+1+1))
    (startSpace : w.length+1 ≤ (s.arrs "starts").length) (heightSpace : w.length ≤ (s.arrs "heights").length) :
    let R := w.length.log2+1
    ∃ t, Lax808846Proofs.Reasoning.Run B (suffixCode q) s t
      ((213*w.length+58*radixBase w+129)*R+(55*R+67)*w.length+66) ∧
      Window t "numbered" (w.length+1) (fun i => (suffixRank w i).val) ∧
      Window t "starts" (w.length+1) (fun i => (suffixOrdering w i).val) ∧
      Window t "heights" w.length (fun i => heightAt w i.val) ∧
      t.vars "length"=w.length ∧ t.vars "rounds"=R := by
  intro R
  have nsmall : w.length < B := by omega
  have one : 1 < B := by omega
  obtain ⟨a,setup,radix,rounds,span,off⟩ := setup_native w s len uf rf one logs
  have lenA := (setup.frame_var "length" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans len
  have sp := space.after setup
  have smallbank : w.length ≤ (a.arrs "history").length := by
    have bound := sp.history
    rw [Nat.succ_mul] at bound; omega
  obtain ⟨b,init,names,archive⟩ := first_row_native w a lenA uf off nsmall one (chars.copy (setup.frame_arr _ (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)))
    sp.numbered.le smallbank
  have openInput := setup.seq init
  obtain ⟨c,levels,past,allRanks⟩ := levels_native w R b nsmall uf one uf2 rf bank jump
    ((openInput.frame_var "length" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans len) ((init.frame_var "radix" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans radix)
    ((init.frame_var "rounds" (by decide)).trans rounds) ((init.frame_var "rowStart" (by decide)).trans off)
    ((init.frame_var "span" (by decide)).trans span) (space.after openInput) archive names
  have built : Lax808846Proofs.Reasoning.Run B (buildRankTable q) s c
      (13+(28*w.length+12+((213*w.length+58*radixBase w+129)*R+6))) := setup.seq (init.seq levels)
  obtain ⟨d,reverse,ln,starts,rank⟩ := invert_all w c nf ((built.frame_var "length" (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)).trans len)
    allRanks (space.after built).numbered (by rw [array_length built]; exact startSpace)
  have both := built.seq reverse
  have depth : d.vars "rounds"=R := (reverse.frame_var _ (by decide)).trans
    ((levels.frame_var _ (by decide)).trans ((init.frame_var _ (by decide)).trans rounds))
  have memory : R*w.length < B := (Nat.mul_le_mul_right w.length (Nat.le_succ R)).trans_lt bank
  obtain ⟨t,heights,valid⟩ := heights_native w d ln depth starts (fun j hj i =>
    (past.copy (reverse.frame_arr "history" (by decide))) j (by omega) i) (pows.copy (both.frame_arr _ (by simp only [rankSetup,buildRankTable,Com.wvars,Com.warrs]; decide)))
    nsmall rf one jump uf memory (by rw [array_length both]; exact heightSpace)
  refine ⟨t,(built.seq (reverse.seq heights)).mono ?_,rank.copy (heights.frame_arr _ (by decide)),
    starts.copy (heights.frame_arr _ (by decide)),valid,(heights.frame_var "length" (by decide)).trans ln,
    (heights.frame_var "rounds" (by decide)).trans depth⟩
  change 13+(28*w.length+12+((213*w.length+58*radixBase w+129)*R+6))+
    (12*w.length+29+((55*R+27)*w.length+6)) ≤ _
  ring_nf; omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.IndexSentinel
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem empty_rank {q : ℕ} (w : List (Fin q)) : rankOfStart w w.length=0 := by
  simp [rankOfStart,suffixRank,orderKey,rankAt]
theorem rank_as_array {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) :
    (suffixRank w i).val=rankOfStart w i.val := by
  have inside : i.val ≤ w.length := Nat.le_of_lt_succ i.isLt
  simp [rankOfStart,inside]
theorem order_as_array {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) :
    (suffixOrdering w i).val=startAt w i.val := by
  have inside : i.val ≤ w.length := Nat.le_of_lt_succ i.isLt
  simp [startAt,inside]
theorem rank_as_padded {q : ℕ} (w : List (Fin q)) (i : Fin (w.length+1)) :
    rankOfStart w i.val=padded (fun j : Fin w.length => rankOfStart w j.val) i.val := by
  by_cases fit : i.val < w.length
  · simp [padded,fit]
  · have eq : i.val=w.length := by have := i.isLt; omega
    simp [padded,fit,eq,empty_rank]
theorem rmq_input {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length) (nf : w.length+1 < B)
    (heights : Window s "heights" w.length (fun j => heightAt w j.val))
    (space : w.length < (s.arrs "heights").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B prepareRMQ s t 11 ∧ t.vars "length"=w.length+1 ∧
      t.vars "lastPos"=w.length ∧ t.vars "stride"=w.length+1 ∧
      Window t "heights" (w.length+1) (fun i => padded (fun j : Fin w.length => heightAt w j.val) i.val) := by
  have input := read_scalar len (show w.length < B by omega)
  have save := Lax808846Proofs.Reasoning.Run.assign (x := "lastPos") input
  let a := s.setVar "lastPos" w.length
  have idx := read_scalar (show a.vars "length"=w.length by simpa [a] using len) (show w.length < B by omega)
  have sentinel := Lax808846Proofs.Reasoning.Run.store (a := "heights") idx (evalB_lit (by omega : 0 < B)) (show w.length < (a.arrs "heights").length from space)
  let b := a.setArr "heights" w.length 0
  have plus := Lax808846Proofs.Reasoning.Run.assign (x := "length") (evalB_bin (op := .add)
    (read_scalar (show b.vars "length"=w.length by simpa [b,a] using len) (by omega)) (evalB_lit (by omega : 1 < B)) nf)
  let c := b.setVar "length" (w.length+1)
  have stride := Lax808846Proofs.Reasoning.Run.assign (x := "stride") (read_scalar (show c.vars "length"=w.length+1 by simp [c]) nf)
  let t := c.setVar "stride" (w.length+1)
  have all : Lax808846Proofs.Reasoning.Run B prepareRMQ s t 11 := save.seq (sentinel.seq (plus.seq stride))
  refine ⟨t,all,by simp [t,c],by simp [t,c,b,a],by simp [t],by rw [array_length all]; exact space,?_⟩
  intro i
  have arr : t.arrs "heights"=(s.arrs "heights").set w.length 0 := by simp [t,c,b,a,Env.setArr]
  rw [arr]
  by_cases last : i.val=w.length
  · rw [last,List.getElem?_set_self space]; simp [padded]
  · have fit : i.val < w.length := by have := i.isLt; omega
    rw [List.getElem?_set_ne (Ne.symm last)]
    simpa only [padded,dif_pos fit] using heights.get ⟨i.val,fit⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.MinTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem rmq_native {B n R : ℕ} (v : Fin n → ℕ) (src bank : String) (sn : src≠bank) (bn : bank≠"minScratch")
    (s : Env) (len : s.vars "length"=n+1) (last : s.vars "lastPos"=n) (rounds : s.vars "rounds"=R)
    (data : Window s src (n+1) (fun i => padded v i.val)) (fit : ∀ i, v i < B)
    (nf : n+1 < B) (rf : R < B) (bankFit : (R+1)*(n+1) < B) (width : n+2^R < B)
    (bankRoom : (R+1)*(n+1) ≤ (s.arrs bank).length) (scratch : n+1 ≤ (s.arrs "minScratch").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (rmqCode src bank) s t
      ((44*(n+1)+28)*R+14*(n+1)+16) ∧
      Rows t bank (fun k (i : Fin (n+1)) => minLevel (padded v) k i.val) (R+1) := by
  let W := n+1
  let val := fun k (i : Fin W) => minLevel (padded v) k i.val
  have one : 1 < B := by omega
  let a := (s.setVar "rowStart" 0).setVar "span" 1
  have z := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart") (evalB_lit (σ := s) (by omega : 0 < B))
  have o := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_lit (σ := s.setVar "rowStart" 0) one)
  have all (k : ℕ) (i : Fin W) : val k i < B := min_level_bound v (by omega) fit k i.val
  have baseRoom : W ≤ (s.arrs bank).length := by rw [Nat.succ_mul] at bankRoom; dsimp [W]; omega
  obtain ⟨b,start,first⟩ := copy_row src bank sn val (k := 0) nf (by simpa [a,W] using len)
    (by simp [a]) (by simpa [W] using nf) ((data.setVar "rowStart" 0).setVar "span" 1) (all 0)
    (fun _ h => by omega) (by simpa [a] using baseRoom)
  let I (k : ℕ) (t : Env) := t.vars "level"=k ∧ t.vars "rounds"=R ∧ t.vars "length"=W ∧
    t.vars "lastPos"=n ∧ t.vars "rowStart"=k*W ∧ t.vars "span"=2^k ∧
    (R+1)*W ≤ (t.arrs bank).length ∧ W ≤ (t.arrs "minScratch").length ∧ Rows t bank val (k+1)
  have pref := z.seq (o.seq start)
  have stable (x : String) (hx : x≠"index") : b.vars x=a.vars x := start.frame_var x (by
    change x∉["index","index"]
    simp [hx])
  have init : I 0 (b.setVar "level" 0) := by
    refine ⟨by simp,?_,?_,?_,?_,?_,?_,?_,first.copy rfl⟩
    · simpa [stable "rounds" (by decide),a] using rounds
    · simpa [stable "length" (by decide),a,W] using len
    · simpa [stable "lastPos" (by decide),a] using last
    · simp [stable "rowStart" (by decide),a]
    · simp [stable "span" (by decide),a]
    · change (R+1)*W ≤ (b.arrs bank).length; rwa [array_length pref]
    · change W ≤ (b.arrs "minScratch").length; rwa [array_length pref]
  have item k (lt : k < R) t (inv : I k t) : ∃ v', Lax808846Proofs.Reasoning.Run B (rmqBody bank) t v' (44*W+20) ∧
      v'.vars "level"=k ∧ I (k+1) (v'.setVar "level" (k+1)) := by
    obtain ⟨ix,rs,ln,lim,off,sp,room,tmp,old⟩ := inv
    have df : 2^(k+1) ≤ 2^R := Nat.pow_le_pow_right (by decide) lt
    have db : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    have big : (k+2)*W ≤ (R+1)*W := Nat.mul_le_mul_right W (by omega)
    have f : (k+2)*W < B := big.trans_lt bankFit
    have f' : (k+1)*W < B := (Nat.mul_le_mul_right W (by omega : k+1 ≤ k+2)).trans_lt f
    obtain ⟨c,compute,row⟩ := minimum_row v bank bn k t ln lim off sp nf (by rw [db] at df; omega) f' fit old tmp
    have cOff := (compute.frame_var "rowStart" (by change "rowStart"∉(computeMinRow "x").wvars; decide)).trans off
    have cLen := (compute.frame_var "length" (by change "length"∉(computeMinRow "x").wvars; decide)).trans ln
    have startOK : k*W+W < B := by rwa [←Nat.succ_mul]
    have move := Lax808846Proofs.Reasoning.Run.assign (x := "rowStart")
      (evalB_bin (op := .add) (read_scalar cOff (by omega)) (read_scalar cLen nf) startOK)
    let d := c.setVar "rowStart" (k*W+W)
    have head := compute.seq move
    have newOff : d.vars "rowStart"=(k+1)*W := by simp [d,Nat.succ_mul]
    have kept : d.arrs bank=t.arrs bank := compute.frame_arr bank (by simp [computeMinRow,tabulate,forRange,up,next,Com.warrs,bn])
    obtain ⟨e,save,updated⟩ := copy_row "minScratch" bank (Ne.symm bn) val nf
      (show d.vars "length"=W by simpa [d] using cLen) newOff f (row.setVar ..) (all _) (old.copy kept)
      (big.trans (by change (R+1)*W ≤ (c.arrs bank).length; rw [array_length compute]; exact room))
    have through := head.seq save
    have now := (through.frame_var "span" (by change "span"∉(Com.seq (Com.seq (computeMinRow "x") moveRow) (copyRow "minScratch" "x")).wvars; decide)).trans sp
    have fitDouble : 2^k+2^k < B := by rw [db] at df; omega
    have amount := read_scalar now (show 2^k < B by omega)
    have more := Lax808846Proofs.Reasoning.Run.assign (x := "span") (evalB_bin (op := .add) amount amount fitDouble)
    let v' := e.setVar "span" (2^k+2^k)
    have run : Lax808846Proofs.Reasoning.Run B (rmqBody bank) t v' (44*W+20) :=
      (compute.seq (move.seq (save.seq more))).mono (by change 30*W+6+(4+(14*W+6+4)) ≤ _; omega)
    have frame (x : String) (clean : x∉(rmqBody "x").wvars) := run.frame_var x (show x∉(rmqBody bank).wvars from clean)
    refine ⟨v',run,(frame _ (by decide)).trans ix,by simp,?_,?_,?_,?_,?_,?_,?_,updated.copy rfl⟩
    · simpa using (frame "rounds" (by decide)).trans rs
    · simpa using (frame "length" (by decide)).trans ln
    · simpa using (frame "lastPos" (by decide)).trans lim
    · simpa [v'] using (save.frame_var "rowStart" (by change "rowStart"∉(copyRow "tmp" "x").wvars; decide)).trans newOff
    · simp [v',db]
    · change (R+1)*W ≤ (v'.arrs bank).length; rwa [array_length run]
    · change W ≤ (v'.arrs "minScratch").length; rwa [array_length run]
  obtain ⟨t,loop,res⟩ := for_range "level" "rounds" (rmqBody bank) I rf (fun _ _ h => ⟨h.1,h.2.1⟩) item b init
  have result := z.seq (o.seq (start.seq loop))
  refine ⟨t,result.mono ?_,res.2.2.2.2.2.2.2.2⟩
  change 2+(2+(14*W+6+((44*W+20+8)*R+6))) ≤ (44*W+28)*R+14*W+16
  rw [show 44*W+20+8=44*W+28 by omega]
  omega
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.SuffixIndexMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem tables_native {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (rounds : s.vars "rounds"=w.length.log2+1) (nf : w.length+1 < B) (rf : w.length.log2+1 < B)
    (capacity : (w.length.log2+1+1)*(w.length+1) < B) (span : w.length+2^(w.length.log2+1) < B)
    (heights : Window s "heights" w.length (fun i => heightAt w i.val)) (sentinel : w.length < (s.arrs "heights").length)
    (numbers : Window s "numbered" (w.length+1) (fun i => (suffixRank w i).val))
    (starts : Window s "starts" (w.length+1) (fun i => (suffixOrdering w i).val))
    (room : ∀ x, x∈["rankMin","heightMin"] → (w.length.log2+1+1)*(w.length+1) ≤ (s.arrs x).length)
    (temp : w.length+1 ≤ (s.arrs "minScratch").length) :
    let R := w.length.log2+1
    ∃ t, Lax808846Proofs.Reasoning.Run B suffixMinima s t ((88*(w.length+1)+56)*R+28*(w.length+1)+45) ∧
      SuffixTables t w nativeNames ∧ t.vars "length"=w.length ∧ t.vars "stride"=w.length+1 := by
  intro R
  let W := w.length+1
  obtain ⟨a,prep,size,last,stride,values⟩ := rmq_input w s len nf heights sentinel
  have depth := (prep.frame_var "rounds" (by decide)).trans rounds
  have high (i : Fin w.length) : heightAt w i.val < B := by
    have lim := ((heights_ok w i.val (heightAt w i.val)).mp (le_refl _)).1; omega
  obtain ⟨b,mkHeight,hTable⟩ := rmq_native (fun i : Fin w.length => heightAt w i.val) "heights" "heightMin"
    (by decide) (by decide) a size last depth values high nf rf capacity span
    (by rw [array_length prep]; exact room _ (by simp)) (by rw [array_length prep]; exact temp)
  have prepTwo := prep.seq mkHeight
  have kept := (numbers.map (rank_as_array w)).copy (prepTwo.frame_arr "numbered" (by decide))
  have row := kept.map (rank_as_padded w)
  obtain ⟨c,mkRank,rTable⟩ := rmq_native (fun i : Fin w.length => rankOfStart w i.val) "numbered" "rankMin"
    (by decide) (by decide) b ((mkHeight.frame_var "length" (by decide)).trans size)
    ((mkHeight.frame_var "lastPos" (by decide)).trans last) ((mkHeight.frame_var "rounds" (by decide)).trans depth)
    row (fun i => (rank_fits w i.val).trans_lt (by omega)) nf rf capacity span
    (by rw [array_length prepTwo]; exact room _ (by simp)) (by rw [array_length prepTwo]; exact temp)
  have built := prepTwo.seq mkRank
  have endVal := (mkRank.frame_var "lastPos" (by decide)).trans ((mkHeight.frame_var "lastPos" (by decide)).trans last)
  have restore := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar endVal (show w.length < B by omega))
  let t := c.setVar "length" w.length
  have prefixRun := prep.seq (mkHeight.seq (mkRank.seq restore))
  refine ⟨t,prefixRun.mono ?_,⟨?_,?_,?_,?_⟩,by simp [t],?_⟩
  · change 11+((44*W+28)*R+14*W+16+((44*W+28)*R+14*W+16+2)) ≤ (88*W+56)*R+28*W+45
    ring_nf; omega
  · exact (kept.copy (mkRank.frame_arr "numbered" (by decide))).setVar ..
  · exact ((starts.map (order_as_array w)).copy (built.frame_arr "starts" (by decide))).setVar ..
  · intro k hk i; exact (hTable.copy (mkRank.frame_arr "heightMin" (by decide))) k (by omega) i
  · intro k hk i; exact rTable k (by omega) i
  · have sc := (mkRank.frame_var "stride" (by decide)).trans ((mkHeight.frame_var "stride" (by decide)).trans stride)
    simpa [t] using sc
/-- Given the letter array and shared word-index tables, build all suffix
data in O((q+n+1)(1+log n)) bounded machine steps. -/
theorem build_suffix_index {B q : ℕ} (w : List (Fin q)) (s : Env) (len : s.vars "length"=w.length)
    (nf : w.length+1 < B) (uf : radixBase w < B) (uf2 : radixBase w*radixBase w < B)
    (rf : w.length.log2+1 < B) (bank : (w.length.log2+1+1)*(w.length+1) < B)
    (jump : w.length+2^(w.length.log2+1) < B)
    (chars : Window s "letters" w.length (fun i => w[i.val].val)) (logs : Window s "logs" (w.length+1) (fun i => i.val.log2))
    (power : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (space : Space s w.length (radixBase w) (w.length.log2+1+1))
    (startSpace : w.length+1 ≤ (s.arrs "starts").length) (heightSpace : w.length < (s.arrs "heights").length)
    (minSpace : ∀ x, x∈["rankMin","heightMin"] → (w.length.log2+1+1)*(w.length+1) ≤ (s.arrs x).length)
    (scratch : w.length+1 ≤ (s.arrs "minScratch").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (buildSuffixIndex q) s t
      (700*(q+w.length+2)*(w.length.log2+2)) ∧ SuffixTables t w nativeNames ∧ QuerySpace B w.length t := by
  let n := w.length
  let R := n.log2+1
  have histBound := (Nat.mul_le_mul_left (R+1) (Nat.le_succ n)).trans_lt bank
  obtain ⟨a,build,ranks,order,heights,ln,rounds⟩ := suffix_native w s len nf uf uf2 rf histBound jump chars
    (logs.get ⟨w.length,by omega⟩) power space startSpace heightSpace.le
  obtain ⟨t,rmq,out,finish,stride⟩ := tables_native w a ln rounds nf rf bank jump heights
    (by rw [array_length build]; exact heightSpace) ranks order
    (fun x hx => by rw [array_length build]; exact minSpace x hx) (by rw [array_length build]; exact scratch)
  have run := build.seq rmq
  have bound : R*(n+1) < B := (Nat.mul_le_mul_right (n+1) (Nat.le_succ R)).trans_lt bank
  refine ⟨t,run.mono ?_,out,finish,stride,?_,?_,nf,rf,bound⟩
  · change (213*n+58*(q+n+1)+129)*R+(55*R+67)*n+66+((88*(n+1)+56)*R+28*(n+1)+45) ≤ 700*(q+n+2)*(R+1)
    ring_nf; omega
  · exact logs.copy (run.frame_arr "logs" (by change "logs"∉(Com.seq (suffixCode 0) suffixMinima).warrs; decide))
  · exact power.copy (run.frame_arr "powers" (by change "powers"∉(Com.seq (suffixCode 0) suffixMinima).warrs; decide))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.DualSuffixMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem reflect_letters {B q : ℕ} (w : List (Fin q)) (s : Env) (size : s.vars "length"=w.length)
    (fit : w.length+1 < B) (alphabet : q < B) (room : w.length ≤ (s.arrs "mirrorLetters").length)
    (chars : Window s "letters" w.length (fun i => w[i.val].val)) :
    ∃ t, Lax808846Proofs.Reasoning.Run B reflectLetters s t (16*w.length+6) ∧
      Window t "mirrorLetters" w.reverse.length (fun i => w.reverse[i.val].val) := by
  let rev (i : Fin w.length) : Fin w.length := ⟨w.length-1-i.val,by have := i.isLt; omega⟩
  have index := ReadAt.index (dst := "mirrorLetters") (s := s) (show w.length < B by omega)
  have len := ReadAt.scalar (dst := "mirrorLetters") (n := w.length) "length" _ (by decide) size (show w.length < B by omega)
  have base := len.bin .sub (ReadAt.lit 1 (by omega : 1 < B)) (fun _ => (show w.length-1 < B by omega))
  have offset := base.bin .sub index (fun i => (show w.length-1-i.val < B by omega))
  have cell := ReadAt.get (idx := rev) offset chars (by decide) (fun i => (w[(rev i).val]).isLt.trans alphabet)
  obtain ⟨t,run,result⟩ := map_native "mirrorLetters" _ _ size (by omega) room cell
  refine ⟨t,run,?_⟩
  have bound := result.size
  constructor
  · simpa using bound
  · intro i
    let j : Fin w.length := ⟨i.val,by simpa using i.isLt⟩
    have val := result.get j
    rw [List.getElem_reverse]
    simpa [rev,j] using val
private theorem keep_forward {q : ℕ} {s t : Env} {w : List (Fin q)} (h : SuffixTables s w nativeNames)
    (frames : ∀ x, x∈["numbered","starts","heightMin","rankMin"] → t.arrs x=s.arrs x) : SuffixTables t w nativeNames :=
  ⟨h.rank.copy (frames _ (by decide)),h.order.copy (frames _ (by decide)),
   h.heightMin.copy (frames _ (by decide)),h.rankMin.copy (frames _ (by decide))⟩
private theorem rewindow {a b : String} {s t : Env} {n : ℕ} {f : Fin n → ℕ}
    (h : Window s a n f) (eq : t.arrs b=s.arrs a) : Window t b n f :=
  ⟨by rw [eq]; exact h.size,fun i => by rw [eq]; exact h.get i⟩
private theorem rerows {a b : String} {s t : Env} {n k : ℕ} {f : ℕ → Fin n → ℕ}
    (h : Rows s a f k) (eq : t.arrs b=s.arrs a) : Rows t b f k :=
  fun j hj i => by rw [eq]; exact h j hj i
private theorem mirror_tables {q : ℕ} {s : Env} (w : List (Fin q)) (h : SuffixTables s w nativeNames) :
    SuffixTables (Rename.env mirrorBank s) w mirrorNames := by
  have cells (x y : String) (eq : mirrorBank.symm x=y) : (Rename.env mirrorBank s).arrs x=s.arrs y := congrArg s.arrs eq
  exact ⟨rewindow h.rank (cells "mirrorRanks" "numbered" (by decide)),rewindow h.order (cells "mirrorStarts" "starts" (by decide)),
    rerows h.heightMin (cells "mirrorHeightMin" "heightMin" (by decide)),rerows h.rankMin (cells "mirrorRankMin" "rankMin" (by decide))⟩
/-- All scratch banks have the same capacity in the fixed physical layout.
Only the four index arrays and the text are given private names. -/
theorem dual_index_native {B q C : ℕ} (w : List (Fin q)) (s : Env)
    (len : s.vars "length"=w.length) (nf : w.length+1 < B) (uf : radixBase w < B) (uf2 : radixBase w*radixBase w < B)
    (rf : w.length.log2+1 < B) (bank : (w.length.log2+1+1)*(w.length+1) < B) (jump : w.length+2^(w.length.log2+1) < B)
    (chars : Window s "letters" w.length (fun i => w[i.val].val))
    (logs : Window s "logs" (w.length+1) (fun i => i.val.log2))
    (power : Window s "powers" (w.length.log2+1) (fun i => 2^i.val))
    (cap : ∀ x, C ≤ (s.arrs x).length) (sz : (w.length.log2+1+1)*(w.length+1) ≤ C) (rad : radixBase w ≤ C) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (dualIndex q) s t (1420*(q+w.length+2)*(w.length.log2+2)) ∧
      SuffixTables t w nativeNames ∧ SuffixTables t w.reverse mirrorNames ∧ QuerySpace B w.length t := by
  let n := w.length
  let u := radixBase w
  let R := n.log2+1
  have short : n+1 ≤ C := by apply le_trans _ sz; change n+1 ≤ (R+1)*(n+1); rw [Nat.add_mul]; omega
  have compact : (R+1)*n ≤ C := (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans sz
  have capacity (t : Env) (all : ∀ x, C ≤ (t.arrs x).length) : Space t n u (R+1) :=
    ⟨lt_of_lt_of_le (Nat.lt_succ_self _) (short.trans (all _)),rad.trans (all _),
      fun k _ => (Nat.le_succ n).trans (short.trans (all k)),compact.trans (all _)⟩
  have build (v : List (Fin q)) (eq : v.length=n) (z : Env) (size : z.vars "length"=n)
      (text : Window z "letters" v.length (fun i => v[i.val].val))
      (logCells : Window z "logs" (n+1) (fun i => i.val.log2)) (powers : Window z "powers" R (fun i => 2^i.val))
      (all : ∀ x, C ≤ (z.arrs x).length) :
      ∃ t, Lax808846Proofs.Reasoning.Run B (buildSuffixIndex q) z t (700*(q+n+2)*(n.log2+2)) ∧
        SuffixTables t v nativeNames ∧ QuerySpace B n t := by
    have base : radixBase v=u := by simp [radixBase,u,eq,n]
    simpa only [eq] using build_suffix_index v z (size.trans eq.symm) (eq ▸ nf)
      (base ▸ uf) (by rwa [base]) (by rwa [eq]) (by rwa [eq]) (by rwa [eq]) text
      (by rw [eq]; exact logCells) (by rw [eq]; exact powers)
      (by rw [eq,base]; exact capacity z all) (by rw [eq]; exact short.trans (all _))
      (by rw [eq]; exact (Nat.lt_succ_self n).trans_le (short.trans (all _)))
      (fun x _ => by rw [eq]; exact sz.trans (all x)) (by rw [eq]; exact short.trans (all _))
  obtain ⟨a,first,forward,sp⟩ := build w rfl s len chars logs power cap
  have letter := chars.copy (first.frame_arr "letters" (by change "letters"∉(buildSuffixIndex 0).warrs; decide))
  obtain ⟨b,reflect,letters⟩ := reflect_letters w a sp.length nf (by dsimp [radixBase] at uf; omega)
    (by rw [array_length first]; exact (Nat.le_succ n).trans (short.trans (cap _))) letter
  have before := first.seq reflect
  let v := Rename.env mirrorBank.symm b
  have clean (x : String) (keep : x≠"mirrorLetters") : b.arrs x=a.arrs x :=
    reflect.frame_arr _ (by change x∉["mirrorLetters"]; simpa using keep)
  have fromMirror (x y : String) (eq : mirrorBank x=y) : v.arrs x=b.arrs y := congrArg b.arrs eq
  have cap' (x : String) : C ≤ (v.arrs x).length := by change C ≤ (b.arrs (mirrorBank x)).length; rw [array_length before]; exact cap _
  have atLen : v.vars "length"=n := (reflect.frame_var _ (by decide)).trans sp.length
  obtain ⟨z,rev,mirror,qry⟩ := build w.reverse List.length_reverse v atLen (rewindow letters (fromMirror "letters" "mirrorLetters" (by decide)))
    (sp.logs.copy ((fromMirror _ _ (by decide)).trans (clean _ (by decide))))
    (sp.powers.copy ((fromMirror _ _ (by decide)).trans (clean _ (by decide)))) cap'
  have last := Rename.run mirrorBank rev
  have stable (x : String) (hx : x∈["numbered","starts","heightMin","rankMin"]) :
      (Rename.env mirrorBank z).arrs x=a.arrs x := by
    have untouched : x∉(Rename.code mirrorBank (buildSuffixIndex q)).warrs := by
      change x∉(Rename.code mirrorBank (buildSuffixIndex 0)).warrs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    have ne : x≠"mirrorLetters" := by intro he; subst x; simp at hx
    exact (last.frame_arr _ untouched).trans (clean _ ne)
  refine ⟨_,(first.seq (reflect.seq last)).mono ?_,keep_forward forward stable,mirror_tables _ mirror,?_⟩
  · change 700*(q+n+2)*(n.log2+2)+(16*n+6+700*(q+n+2)*(n.log2+2)) ≤ 1420*(q+n+2)*(n.log2+2)
    ring_nf; omega
  · exact qry.copy rfl rfl (congrArg z.arrs (by decide : mirrorBank.symm "logs"="logs"))
      (congrArg z.arrs (by decide : mirrorBank.symm "powers"="powers"))
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridLoopBudget
section
namespace BackreferenceMatching.Repetition
theorem probes_shifted (n : ℕ) : (∑ u∈Finset.range n, (n/(u+1)+1)) ≤ n*(n.log2+2) := by
  have set : (Finset.range n).image (fun u => u+1)=Finset.Icc 1 n := by
    ext j
    constructor
    · intro h; obtain ⟨i,hit,rfl⟩ := Finset.mem_image.mp h; simp at hit ⊢; omega
    · intro h; obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp h
      exact Finset.mem_image.mpr ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
  have inj : Set.InjOn (fun u : ℕ => u+1) (Finset.range n : Set ℕ) := fun _ _ _ _ eq => Nat.add_right_cancel eq
  have eq := Finset.sum_image (f := fun p => n/p+1) inj
  rw [set] at eq
  rw [←eq]; exact all_grid_probes n
end BackreferenceMatching.Repetition
end

-- BackreferenceMatching.GridProducer
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
structure GridContext {q : ℕ} (B : ℕ) (w : Word q) (s : Env) : Prop where
  space : QuerySpace B w.length s
  forward : SuffixTables s w nativeNames
  backward : SuffixTables s w.reverse mirrorNames
def gridBanks := ["logs","powers","numbered","starts","heightMin","rankMin","mirrorRanks","mirrorStarts","mirrorHeightMin","mirrorRankMin"]
theorem GridContext.keep {q B : ℕ} {w : Word q} {s t : Env} (p : GridContext B w s)
    (len : t.vars "length"=s.vars "length") (stride : t.vars "stride"=s.vars "stride")
    (mem : ∀ x, x∈gridBanks → t.arrs x=s.arrs x) : GridContext B w t :=
  ⟨p.space.copy len stride (mem _ (by decide)) (mem _ (by decide)),
   ⟨p.forward.rank.copy (mem _ (by decide)),p.forward.order.copy (mem _ (by decide)),
    p.forward.heightMin.copy (mem _ (by decide)),p.forward.rankMin.copy (mem _ (by decide))⟩,
   ⟨p.backward.rank.copy (mem _ (by decide)),p.backward.order.copy (mem _ (by decide)),
    p.backward.heightMin.copy (mem _ (by decide)),p.backward.rankMin.copy (mem _ (by decide))⟩⟩
theorem GridContext.set {q B : ℕ} {w : Word q} {s : Env} (p : GridContext B w s) (i : String) (v : ℕ)
    (a : i≠"length") (b : i≠"stride") : GridContext B w (s.setVar i v) :=
  p.keep (by simp [Env.setVar,Ne.symm a]) (by simp [Env.setVar,Ne.symm b]) (fun _ _ => rfl)
theorem grid_item {B q : ℕ} (w : Word q) (s : Env) (p z : ℕ) (xs : List PowerRecord) (ctx : GridContext B w s)
    (pv : s.vars "period"=p) (key : s.vars "gridIndex"=z) (hp : 0 < p) (pw : p ≤ w.length) (zv : z < w.length/p+1)
    (word : 2*w.length+2 < B) (old : RecordBuffer s xs)
    (space : xs.length+(probeRecords (suffixPowerIndex w) p (z*p)).length < B)
    (room : ∀ x, x∈recordBanks → xs.length+(probeRecords (suffixPowerIndex w) p (z*p)).length ≤ (s.arrs x).length) :
    let rs := probeRecords (suffixPowerIndex w) p (z*p)
    ∃ t, Lax808846Proofs.Reasoning.Run B gridItem s t (400+33*rs.length) ∧ GridContext B w t ∧
      t.vars "period"=p ∧ RecordBuffer t (xs++rs) := by
  intro rs
  have within : z*p ≤ w.length := (Nat.le_div_iff_mul_le hp).mp (by omega)
  have small : z < B := by have le := Nat.mul_le_mul_left z hp; simp at le; omega
  have anchor := Lax808846Proofs.Reasoning.Run.assign (x := "anchor") (evalB_bin (op := .mul)
    (read_scalar key small) (read_scalar pv (show p < B by omega)) (show z*p < B by omega))
  let u := s.setVar "anchor" (z*p)
  have sp := ctx.set "anchor" (z*p) (by decide) (by decide)
  obtain ⟨v,plan,found⟩ := plan_native w nativeNames mirrorNames u (z*p) p (by simp [u]) (by simpa [u] using pv)
    within pw hp (dvd_mul_left ..) word sp.space sp.forward sp.backward
  have prep := anchor.seq plan
  have per := (prep.frame_var "period" (by decide)).trans pv
  have kept := old.frame (prep.frame_var "numRecords" (by decide)) (fun x _ => prep.frame_arr x (by change x∉([] : List String); simp))
  obtain ⟨t,emit,saved⟩ := emit_offsets (B := B) w v p (z*p) xs per hp (by omega) (by omega) kept found
    (by rwa [found]) (fun x hx => by rw [found,array_length prep]; exact room x hx)
  have run := anchor.seq (plan.seq emit)
  have stable (x : String) (hx : x∈gridBanks) : t.arrs x=s.arrs x := by
    apply run.frame_arr
    change x∉["savedStart","savedPeriod","savedExponent"]
    simp only [gridBanks,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact ⟨t,run.mono (by rw [found]; change 4+(378+(33*rs.length+6)) ≤ _; omega),
    ctx.keep (run.frame_var _ (by decide)) (run.frame_var _ (by decide)) stable,
    (run.frame_var _ (by decide)).trans pv,by simpa only [found] using saved⟩
theorem sum_batch_sizes (f : ℕ → List PowerRecord) (n : ℕ) : (∑ i∈Finset.range n,(f i).length)=(batches f n).length := by
  induction n with
  | zero => simp [batches]
  | succ n ih => rw [Finset.sum_range_succ,ih,batches_succ,List.length_append]
theorem period_native {B q : ℕ} (w : Word q) (s : Env) (xs : List PowerRecord) (p : ℕ) (ctx : GridContext B w s)
    (pv : s.vars "period"=p) (hp : 0 < p) (pw : p ≤ w.length) (count : s.vars "probeCount"=w.length/p+1)
    (word : 2*w.length+2 < B) (old : RecordBuffer s xs) :
    let f := fun z => probeRecords (suffixPowerIndex w) p (z*p)
    let h := w.length/p+1
    xs.length+(batches f h).length < B →
    (∀ x, x∈recordBanks → xs.length+(batches f h).length ≤ (s.arrs x).length) →
    ∃ t, Lax808846Proofs.Reasoning.Run B periodLoop s t (408*h+33*(batches f h).length+6) ∧
      GridContext B w t ∧ RecordBuffer t (xs++batches f h) := by
  intro f h fit room
  let P := fun t : Env => GridContext B w t ∧ t.vars "period"=p
  have hf : h < B := by have := Nat.div_le_self w.length p; dsimp [h]; omega
  obtain ⟨t,run,state,buffer⟩ := batch_loop "gridIndex" "probeCount" gridItem P f (fun z => 400+33*(f z).length)
    s xs count hf (by decide) (by decide) (by decide) (by decide)
    (fun u k h => ⟨h.1.set _ _ (by decide) (by decide),by simpa using h.2⟩) ⟨ctx,pv⟩ old fit room
    (fun k hit u prior mem ix _ buffer fit room => by
      obtain ⟨v,go,ctx',pv',out⟩ := grid_item w u p k prior mem.1 mem.2 ix hp pw hit word buffer fit room
      exact ⟨v,go,⟨ctx',pv'⟩,out⟩)
  refine ⟨t,run.mono ?_,state.1,buffer⟩
  change (∑ z∈Finset.range h,(400+33*(f z).length+8))+6 ≤ 408*h+33*(batches f h).length+6
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum,sum_batch_sizes]
  simp only [Nat.cast_id]
  exact le_of_eq (by ring)
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.GridEnumerationMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Repetition
theorem record_count {X : Type} {w : List X} (D : PowerIndex w) : (records D).length ≤ 4*(w.length+1)*(w.length.log2+1) := by
  have less (xs : List PowerRecord) (all : ∀ r∈xs, 1 ≤ r.exponent) : xs.length ≤ (xs.map PowerRecord.exponent).sum := by
    induction xs with
    | nil => simp
    | cons r xs ih =>
      have h := all r (by simp)
      have tail := ih (fun u mem => all u (by simp [mem]))
      simp only [List.length_cons,List.map_cons,List.sum_cons]; omega
  exact (less _ (fun r hit => (by decide : 1 ≤ 2).trans (record_inside ((all_records D r).mp hit)).1)).trans (record_exponents D)
theorem enumerate_native {B q : ℕ} (w : Word q) (s : Env) (index : GridContext B w s) (word : 2*w.length+2 < B)
    (countFits : 4*(w.length+1)*(w.length.log2+1) < B)
    (room : ∀ x, x∈recordBanks → 4*(w.length+1)*(w.length.log2+1) ≤ (s.arrs x).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B enumerateCode s t (600*(w.length+1)*(w.length.log2+2)) ∧
      RecordBuffer t (records (suffixPowerIndex w)) ∧ GridContext B w t := by
  let n := w.length
  let D := suffixPowerIndex w
  let probes := fun (u : ℕ) => n/(u+1)+1
  let family := fun u => batches (fun z => probeRecords D (u+1) (z*(u+1))) (probes u)
  have total : batches family n=records D := rfl
  have upper := record_count D
  have enough : (batches family n).length < B := total ▸ upper.trans_lt countFits
  have init := Lax808846Proofs.Reasoning.Run.assign (x := "numRecords") (evalB_lit (σ := s) (show 0 < B by omega))
  let a := s.setVar "numRecords" 0
  have aCtx := index.set "numRecords" 0 (by decide) (by decide)
  have empty : RecordBuffer a [] := ⟨by simp [a],by simp⟩
  let cost := fun u => 408*(probes u)+33*(family u).length+16
  obtain ⟨t,run,ctx,out⟩ := batch_loop (B := B) (n := n) "periodIndex" "length" periodItem (GridContext B w) family cost a [] aCtx.space.length
    (by omega) (by decide) (by decide) (by decide) (by decide) (fun _ _ h => h.set _ _ (by decide) (by decide)) aCtx empty
    (by simpa using enough) (fun x hx => by change 0+(batches family n).length ≤ (s.arrs x).length; rw [Nat.zero_add,total]; exact upper.trans (room x hx))
    (fun u inside v prior old counter size buf fit storage => by
      let p := u+1
      have pf : p < B := by dsimp [p]; omega
      have initP := Lax808846Proofs.Reasoning.Run.assign (x := "period") (evalB_bin (op := .add)
        (read_scalar counter (show u < B by omega)) (evalB_lit (show 1 < B by omega)) pf)
      let b := v.setVar "period" p
      have pval : b.vars "period"=p := by simp [b]
      have len : b.vars "length"=n := by simpa [b] using size
      have div := evalB_bin (op := .div) (read_scalar len (show n < B by omega)) (read_scalar pval pf)
        ((Nat.div_le_self n p).trans_lt (by omega))
      have setH := Lax808846Proofs.Reasoning.Run.assign (x := "probeCount") (evalB_bin (op := .add) div
        (evalB_lit (show 1 < B by omega)) (show n/p+1 < B by have h := Nat.div_le_self n p; dsimp [n] at *; omega))
      let z := b.setVar "probeCount" (n/p+1)
      have prep := initP.seq setH
      have prepCtx := (old.set "period" p (by decide) (by decide)).set "probeCount" (n/p+1) (by decide) (by decide)
      obtain ⟨endState,scan,last,stored⟩ := period_native w z prior p prepCtx (by simp [z,b]) (by dsimp [p]; omega)
        (by dsimp [p]; omega) (by simp [z,n]) word (buf.frame (prep.frame_var _ (by decide))
        (fun x _ => prep.frame_arr x (by change x∉([] : List String); simp))) fit
        (fun x hx => by change prior.length+(family u).length ≤ (v.arrs x).length; exact storage x hx)
      exact ⟨endState,(prep.seq scan).mono (by change 4+6+(408*(probes u)+33*(family u).length+6) ≤ cost u; dsimp [cost]; omega),
        last,stored⟩)
  have work := init.seq run
  have totalCount : (batches family n).length ≤ 4*(n+1)*(n.log2+1) := total ▸ upper
  have grid : (∑ u∈Finset.range n, probes u) ≤ n*(n.log2+2) := probes_shifted n
  refine ⟨t,work.mono ?_,by simpa only [List.nil_append,total] using out,ctx⟩
  change 2+((∑ k∈Finset.range n,(408*(probes k)+33*(family k).length+16+8))+6) ≤ 600*(n+1)*(n.log2+2)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum,sum_batch_sizes]
  nlinarith
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianIntervals
section
namespace BackreferenceMatching.SubstringIndex
def leastPosition (v : ℕ → ℕ) (n a b : ℕ) :=
  intervalMin (fun i => v i*(n+1)+i) a b%(n+1)
theorem least_position (v : ℕ → ℕ) {n a b : ℕ} (nonempty : a < b) (fit : b ≤ n) :
    let k := leastPosition v n a b
    a ≤ k ∧ k < b ∧ ∀ j, a ≤ j → j < b → v k ≤ v j := by
  let keys := fun i => v i*(n+1)+i
  obtain ⟨k,left,right,same⟩ := range_attained keys a b nonempty
  have inside : k < n+1 := by omega
  have decode : leastPosition v n a b=k := by
    change intervalMin keys a b%(n+1)=k
    rw [←same]
    simp [keys,Nat.add_mod,Nat.mod_eq_of_lt inside]
  simp only [decode]
  refine ⟨left,right,?_⟩
  intro j lo hi
  have le := (interval_min_spec keys nonempty (intervalMin keys a b)).mp (le_refl _) j lo hi
  rw [←same] at le
  by_contra! bad
  have split := (packed_lt (n+1) (v j) j (v k) k (by omega) inside).mpr (Or.inl bad)
  exact (not_lt_of_ge le) split
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianBoundaries
section
namespace BackreferenceMatching.SubstringIndex
theorem key_injective {v : ℕ → ℕ} {n i j : ℕ} (hi : i < n+1) (hj : j < n+1)
    (eq : heightKey v n i=heightKey v n j) : i=j := by
  have modEq := congrArg (fun x => x%(n+1)) eq
  simpa [heightKey,Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using modEq
theorem least_key (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n) :
    let k := leastPosition v n a b
    heightKey v n k=intervalMin (heightKey v n) a b ∧
    ∀ j,a ≤ j → j < b → j≠k → heightKey v n k < heightKey v n j := by
  intro k
  obtain ⟨i,lo,hi,eq⟩ := range_attained (heightKey v n) a b ab
  have inside : i < n+1 := by omega
  have decode : k=i := by
    change intervalMin (heightKey v n) a b%(n+1)=i
    rw [←eq]; simp [heightKey,Nat.add_mod,Nat.mod_eq_of_lt inside]
  rw [decode]
  refine ⟨eq,?_⟩
  intro j low high ne
  have shortest := (interval_min_spec (heightKey v n) ab _).mp (le_refl _) j low high
  rw [←eq] at shortest
  exact lt_of_le_of_ne shortest (fun e => ne (key_injective inside (by omega) e).symm)
def Bordered (keys : ℕ → ℕ) (n a b : ℕ) : Prop :=
  ∀ j,a ≤ j → j < b → (0 < a → keys (a-1) < keys j) ∧ (b < n → keys b < keys j)
theorem root_bordered (keys : ℕ → ℕ) (n : ℕ) : Bordered keys n 0 n := by
  intro j _ _; exact ⟨fun h => by omega,fun h => by omega⟩
theorem split_bordered (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n)
    (parent : Bordered (heightKey v n) n a b) :
    let k := leastPosition v n a b
    Bordered (heightKey v n) n a k ∧ Bordered (heightKey v n) n (k+1) b := by
  intro k
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ k at lo
  change k < b at hi
  have minKey := (least_key v ab fit).2
  constructor
  · intro j low high
    exact ⟨(parent j low (by omega)).1,fun _ => minKey j low (by omega) (by change j≠k; omega)⟩
  · intro j low high
    exact ⟨fun _ => by simpa only [Nat.add_sub_cancel] using minKey j (by omega) high (by change j≠k; omega),
      (parent j (by omega) high).2⟩
theorem lengths_of_split (v : ℕ → ℕ) {n a b : ℕ} (ab : a < b) (fit : b ≤ n)
    (parent : Bordered (heightKey v n) n a b) :
    let k := leastPosition v n a b
    (∀ t,leftAllowed (heightKey v n) k t ↔ t ≤ k-a) ∧
    (∀ t,rightAllowed (heightKey v n) n k t ↔ t ≤ b-k-1) := by
  intro k
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ k at lo
  change k < b at hi
  have minKey := (least_key v ab fit).2
  obtain ⟨left,right⟩ := parent k lo hi
  constructor
  · intro t
    constructor
    · rintro ⟨size,ok⟩
      by_contra! tooLarge
      have smaller := left (by omega)
      exact (not_lt_of_ge (ok (a-1) (by omega) (by omega))) smaller
    · intro good
      exact ⟨by omega,fun i li ri => (minKey i (by omega) (by omega) (by change i≠k; omega)).le⟩
  · intro t
    constructor
    · rintro ⟨size,ok⟩
      by_contra! tooLarge
      exact (not_lt_of_ge (ok b hi (by omega))) (right (by omega))
    · intro good
      exact ⟨by omega,fun i li ri => (minKey i (by omega) (by omega) (by change i≠k; omega)).le⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianThresholds
section
namespace BackreferenceMatching.SubstringIndex
theorem key_left {v : ℕ → ℕ} {n k j : ℕ} (inside : k < n) (left : j < k) :
    heightKey v n k ≤ heightKey v n j ↔ v k < v j := by
  have cmp := packed_lt (n+1) (v j) j (v k) k (by omega) (by omega)
  unfold heightKey
  omega
theorem key_right {v : ℕ → ℕ} {n k j : ℕ} (inside : j < n) (right : k < j) :
    heightKey v n k ≤ heightKey v n j ↔ v k ≤ v j := by
  have cmp := packed_lt (n+1) (v j) j (v k) k (by omega) (by omega)
  unfold heightKey
  omega
theorem left_min_test (v : ℕ → ℕ) {n k t : ℕ} (inside : k < n) (pos : 0 < t) (fit : t ≤ k) :
    leftAllowed (heightKey v n) k t ↔ v k < intervalMin v (k-t) k := by
  have size : k-t < k := by omega
  have lower := interval_min_spec v size (v k+1)
  constructor
  · intro h
    exact lower.mpr (fun i lo hi => (key_left inside hi).mp (h.2 i lo hi))
  · intro h
    exact ⟨fit,fun i lo hi => (key_left inside hi).mpr (lower.mp h i lo hi)⟩
theorem right_min_test (v : ℕ → ℕ) {n k t : ℕ} (pos : 0 < t) (fit : k+1+t ≤ n) :
    rightAllowed (heightKey v n) n k t ↔ v k ≤ intervalMin v (k+1) (k+1+t) := by
  have size : k+1 < k+1+t := by omega
  have lower := interval_min_spec v size (v k)
  constructor
  · intro h
    exact lower.mpr (fun i lo hi => (key_right (by omega : i < n) lo).mp (h.2 i lo hi))
  · intro h
    exact ⟨fit, fun i lo hi => (key_right (by omega : i < n) lo).mpr (lower.mp h i lo hi)⟩
theorem cut_interval_exists (v : ℕ → ℕ) {n k : ℕ} {a b : ℕ} (fit : b ≤ n) (parent : Bordered (heightKey v n) n a b)
    (lk : a ≤ k) (rk : k < b) :
    ∃ l u, a ≤ l ∧ l ≤ k ∧ k < u ∧ u ≤ b ∧ Bordered (heightKey v n) n l u ∧ leastPosition v n l u=k := by
  have ab : a < b := by omega
  let mid := leastPosition v n a b
  obtain ⟨lo,hi,_⟩ := least_position v ab fit
  change a ≤ mid at lo
  change mid < b at hi
  obtain ⟨left,right⟩ := split_bordered v ab fit parent
  rcases lt_trichotomy k mid with less|eq|greater
  · obtain ⟨l,u,al,x,y,ub,data,h⟩ := cut_interval_exists v (a := a) (b := mid) (by omega) left lk less
    exact ⟨l,u,al,x,y,by omega,data,h⟩
  · exact ⟨a,b,le_rfl,lk,rk,le_rfl,parent,eq.symm⟩
  · obtain ⟨l,u,al,x,y,ub,data,h⟩ := cut_interval_exists v (a := mid+1) (b := b) fit right greater rk
    exact ⟨l,u,by omega,x,y,ub,data,h⟩
termination_by b-a
decreasing_by all_goals omega
theorem every_cut_has_lengths (v : ℕ → ℕ) {n k : ℕ} (inside : k < n) :
    ∃ left right, left ≤ k ∧ k+1+right ≤ n ∧
      (∀ t,leftAllowed (heightKey v n) k t ↔ t ≤ left) ∧ (∀ t,rightAllowed (heightKey v n) n k t ↔ t ≤ right) := by
  obtain ⟨a,b,_,lo,hi,fit,border,mid⟩ := cut_interval_exists v (a := 0) (b := n) (le_refl _) (root_bordered _ _) (Nat.zero_le k) inside
  have bound := lengths_of_split v (show a < b by omega) fit border
  rw [mid] at bound
  exact ⟨k-a,b-k-1,by omega,by omega,bound⟩
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.CartesianGeometry
section
namespace BackreferenceMatching.SubstringIndex
noncomputable section
private theorem greatest_threshold (P : ℕ → Prop) [DecidablePred P] (n a : ℕ) (fit : a ≤ n) (range : ∀ t,P t ↔ t ≤ a) :
    Nat.findGreatest P n=a := by
  have member := (range a).mpr (le_refl _)
  exact Nat.le_antisymm ((range _).mp (Nat.findGreatest_spec fit member)) (Nat.le_findGreatest fit member)
theorem reaches (v : ℕ → ℕ) {n k : ℕ} (fit : k < n) :
    leftReach v n k ≤ k ∧ k+1+rightReach v n k ≤ n ∧
    (∀ t,leftAllowed (heightKey v n) k t ↔ t ≤ leftReach v n k) ∧
    (∀ t,rightAllowed (heightKey v n) n k t ↔ t ≤ rightReach v n k) := by
  classical
  obtain ⟨a,b,af,bf,lt,rt⟩ := every_cut_has_lengths v fit
  have left : leftReach v n k=a := greatest_threshold _ _ _ af lt
  have right : rightReach v n k=b := greatest_threshold _ _ _ (by omega) rt
  rw [left,right]
  exact ⟨af,bf,lt,rt⟩
end
end BackreferenceMatching.SubstringIndex
end

-- BackreferenceMatching.SearchBoundaryMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def searchScalars : List String := ["searchStep","searchStride","searchBest","probeLength"]
theorem commit_probe {B p best : ℕ} (s : Env) (success : Bool) (bit : s.vars "probeOk"=success.toNat)
    (value : s.vars "probeLength"=p) (pf : p < B) (one : 1 < B) (old : s.vars "searchBest"=best) :
    ∃ t,Lax808846Proofs.Reasoning.Run B commitProbe s t 6 ∧
      t.vars "searchBest"=(if success then p else best) ∧ (t=s ∨ t=s.setVar "searchBest" p) := by
  have cmp := evalB_condLt (evalB_lit (σ := s) (by omega : 0 < B)) (read_scalar bit (bool_word success one))
  cases success with
  | false =>
    have r := Lax808846Proofs.Reasoning.Run.ite_false (c := .assign "searchBest" (.var "probeLength"))
      (cmp.trans (congrArg some (by decide))) Lax808846Proofs.Reasoning.Run.skip
    exact ⟨s,r.mono (by decide),old,Or.inl rfl⟩
  | true =>
    have set := Lax808846Proofs.Reasoning.Run.assign (x := "searchBest") (read_scalar value pf)
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_true (d := .skip) (cmp.trans (congrArg some (by decide))) set,by simp,Or.inr rfl⟩
def SearchFrame (test : Com) := ∀ a∈["searchStep","searchRounds","searchStride","searchBest","probeLength"],a∉test.wvars
/-- A threshold test is called once per binary digit. The search also covers the two endpoints. -/
theorem boundary_native {B R target K : ℕ} (test : Com) (P : Env → Prop)
    (closed : ∀ s, P s → ∀ name∈searchScalars,∀ v,P (s.setVar name v)) (frame : SearchFrame test)
    (testRun : ∀ s,P s → ∀ probe,s.vars "probeLength"=probe → probe < B →
      ∃ t,Lax808846Proofs.Reasoning.Run B test s t K ∧ P t ∧ t.vars "probeOk"=(decide (probe ≤ target)).toNat)
    (s : Env) (ctx : P s) (rounds : s.vars "searchRounds"=R) (width : s.vars "initialStride"=2^R)
    (fits : target+2^R < B) (contained : target < 2^R) (rf : R < B) (two : 2 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (boundaryCode test) s t ((K+22)*R+10) ∧ P t ∧ t.vars "searchBest"=target := by
  let I := fun k (u : Env) => u.vars "searchStep"=k ∧ u.vars "searchRounds"=R ∧ P u ∧
    u.vars "searchStride"=2^(R-k) ∧ u.vars "searchBest" ≤ target ∧ target < u.vars "searchBest"+2^(R-k)
  let a := s.setVar "searchBest" 0
  let b := a.setVar "searchStride" (2^R)
  have zero := Lax808846Proofs.Reasoning.Run.assign (x := "searchBest") (evalB_lit (σ := s) (by omega : 0 < B))
  have set := Lax808846Proofs.Reasoning.Run.assign (x := "searchStride")
    (read_scalar (show a.vars "initialStride"=2^R by simpa [a] using width) (show 2^R < B by omega))
  have ctxA := closed s ctx "searchBest" (by decide) 0
  have ctxB := closed a ctxA "searchStride" (by decide) (2^R)
  have initial : I 0 (b.setVar "searchStep" 0) := by
    refine ⟨by simp,by simpa [a,b] using rounds,closed b ctxB _ (by decide) _,?_,?_,?_⟩
    · simp [b]
    · simp [a,b]
    · simpa [a,b] using contained
  have item k (lt : k < R) u (inv : I k u) :
      ∃ z,Lax808846Proofs.Reasoning.Run B (searchBody test) u z (K+14) ∧ z.vars "searchStep"=k ∧ I (k+1) (z.setVar "searchStep" (k+1)) := by
    obtain ⟨idx,limit,live,stride,below,above⟩ := inv
    let v := 2^(R-(k+1))
    let a₀ := u.vars "searchBest"
    let p := a₀+v
    have peel : R-k=(R-(k+1))+1 := by omega
    have double : 2^(R-k)=v*2 := by rw [peel,pow_succ]
    have vf : v ≤ 2^R := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
    have sf : 2^(R-k) < B := (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans_lt (by omega)
    have pf : p < B := by dsimp [p,a₀]; omega
    have half := evalB_bin (op := .div) (read_scalar stride sf) (evalB_lit two)
      (show 2^(R-k)/2 < B by have := Nat.div_le_self (2^(R-k)) 2; omega)
    have he : 2^(R-k)/2=v := by simp [double]
    have halve := Lax808846Proofs.Reasoning.Run.assign (x := "searchStride") (half.trans (congrArg some he))
    let u₁ := u.setVar "searchStride" v
    have probe := Lax808846Proofs.Reasoning.Run.assign (x := "probeLength")
      (evalB_bin (op := .add) (read_scalar (show u₁.vars "searchBest"=a₀ by simp [u₁,a₀]) (by dsimp [a₀]; omega))
        (read_scalar (show u₁.vars "searchStride"=v by simp [u₁]) (by omega)) pf)
    let u₂ := u₁.setVar "probeLength" p
    have live₂ := closed u₁ (closed u live "searchStride" (by decide) v) "probeLength" (by decide) p
    obtain ⟨t,tested,liveT,ok⟩ := testRun u₂ live₂ p (by simp [u₂]) pf
    have keep (name : String) (mem : name∈["searchStep","searchRounds","searchStride","searchBest","probeLength"]) :=
      tested.frame_var name (frame name mem)
    obtain ⟨z,commit,result,which⟩ := commit_probe t (decide (p ≤ target)) ok
      ((keep _ (by decide)).trans (by simp [u₂])) pf (by omega)
      (show t.vars "searchBest"=a₀ from (keep _ (by decide)).trans (by simp [u₂,u₁,a₀]))
    have after (name : String) (free : name≠"searchBest") := commit.frame_var name (show name∉["searchBest"] by simp [free])
    have liveZ : P z := which.elim (fun e => e ▸ liveT) (fun e => e ▸ closed t liveT "searchBest" (by decide) p)
    have pos : z.vars "searchStep"=k := (after _ (by decide)).trans ((keep _ (by decide)).trans (by simpa [u₂,u₁] using idx))
    have hi : target < a₀+v*2 := by simpa [a₀,double] using above
    refine ⟨z,(halve.seq (probe.seq (tested.seq commit))).mono (by change 4+(4+(K+6)) ≤ _; omega),pos,
      by simp,?_,closed z liveZ _ (by decide) _,?_,?_,?_⟩
    · change z.vars "searchRounds"=R
      exact (after "searchRounds" (by decide)).trans ((keep _ (by decide)).trans (by simpa [u₂,u₁] using limit))
    · change z.vars "searchStride"=v
      exact (after _ (by decide)).trans ((keep _ (by decide)).trans (by simp [u₂,u₁]))
    · change z.vars "searchBest" ≤ target
      rw [result]; split <;> rename_i hv <;> simp_all [p,a₀]
    · change target < z.vars "searchBest"+v
      rw [result]; by_cases hit : p ≤ target <;> simp [hit,p] <;> omega
  obtain ⟨t,loop,last⟩ := for_range "searchStep" "searchRounds" (searchBody test) I rf (fun _ _ h => ⟨h.1,h.2.1⟩) item b initial
  obtain ⟨_,_,endP,_,lower,upper⟩ := last
  simp only [Nat.sub_self,pow_zero] at upper
  exact ⟨t,(zero.seq (set.seq loop)).mono (by change 2+(2+((K+14+8)*R+6)) ≤ _; rw [Nat.add_assoc K 14 8]; omega),endP,by omega⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianRangeChecks
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def scanLo (right : Bool) (base amount : ℕ) := if right then base else base-amount
def scanHi (right : Bool) (base amount : ℕ) := if right then base+amount else base
def rangeAnswer (heights : ℕ → ℕ) (right : Bool) (base avail threshold amount : ℕ) : Bool :=
  decide (amount ≤ avail ∧ (amount=0 ∨ threshold ≤ intervalMin heights (scanLo right base amount) (scanHi right base amount)))
structure RangeEnvironment {q : ℕ} (B : ℕ) (names : SuffixNames) (w : Word q) (base avail threshold : ℕ) (s : Env) : Prop where
  space : QuerySpace B w.length s
  index : SuffixTables s w names
  anchor : s.vars "boundaryBase"=base
  room : s.vars "available"=avail
  cutoff : s.vars "threshold"=threshold
theorem range_ends_native {B base amount : ℕ} (right : Bool) (s : Env) (anchor : s.vars "boundaryBase"=base)
    (probe : s.vars "probeLength"=amount) (bf : base < B) (af : amount < B) (endFit : scanHi right base amount < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (boundaryEnds right) s t 6 ∧
      t.vars "low"=scanLo right base amount ∧ t.vars "end"=scanHi right base amount := by
  cases right with
  | false =>
    have low := Lax808846Proofs.Reasoning.Run.assign (x := "low")
      (evalB_bin (op := .sub) (read_scalar anchor bf) (read_scalar probe af) (show base-amount < B by omega))
    let v := s.setVar "low" (base-amount)
    have hi := Lax808846Proofs.Reasoning.Run.assign (x := "end")
      (read_scalar (show v.vars "boundaryBase"=base by simpa [v] using anchor) bf)
    exact ⟨_,low.seq hi,by simp [v,scanLo],by simp [scanHi]⟩
  | true =>
    have low := Lax808846Proofs.Reasoning.Run.assign (x := "low") (read_scalar anchor bf)
    let v := s.setVar "low" base
    have hi := Lax808846Proofs.Reasoning.Run.assign (x := "end") (evalB_bin (op := .add)
      (read_scalar (show v.vars "boundaryBase"=base by simpa [v] using anchor) bf)
      (read_scalar (show v.vars "probeLength"=amount by simpa [v] using probe) af) endFit)
    exact ⟨_,low.seq hi,by simp [v,scanLo],by simp [scanHi]⟩
theorem good_minimum_native {B minValue threshold : ℕ} (s : Env) (minReg : s.vars "minimum"=minValue)
    (cutoff : s.vars "threshold"=threshold) (mf : minValue < B) (tf : threshold < B) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B goodMinimum s t 6 ∧ t.vars "probeOk"=(decide (threshold ≤ minValue)).toNat := by
  have cond := evalB_condLt (read_scalar minReg mf) (read_scalar cutoff tf)
  by_cases small : minValue < threshold
  · have set := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) (show 0 < B by omega))
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_true (d := probeBit 1) (cond.trans (congrArg some (by simp [small]))) set,
      by simp [Nat.not_le.mpr small]⟩
  · have set := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) one)
    exact ⟨_,Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 0) (cond.trans (congrArg some (by simp [small]))) set,
      by simp [Nat.le_of_not_gt small]⟩
theorem real_range_native {B q base avail threshold amount : ℕ} (names : SuffixNames) (w : Word q) (right : Bool) (s : Env)
    (data : RangeEnvironment B names w base avail threshold s) (anchorFit : base ≤ w.length)
    (bounds : scanLo right base amount < scanHi right base amount ∧ scanHi right base amount ≤ w.length)
    (probe : s.vars "probeLength"=amount) (af : amount < B) (tf : threshold < B) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (realRangeTest names right) s t 42 ∧
      t.vars "probeOk"=(decide (threshold ≤ intervalMin (heightAt w) (scanLo right base amount) (scanHi right base amount))).toNat := by
  let l := scanLo right base amount
  let r := scanHi right base amount
  have width := data.space.fits
  obtain ⟨u,ends,lo,hi⟩ := range_ends_native right s data.anchor probe (by omega) af (by omega)
  have nos (a : String) (h : a∉["low","end"]) : u.vars a=s.vars a := ends.frame_var a (by cases right <;> exact h)
  have arrays (a : String) : u.arrs a=s.arrs a := ends.frame_arr a (by cases right <;> change a∉([] : List String) <;> simp)
  have space := data.space.copy (nos _ (by decide)) (nos _ (by decide)) (arrays _) (arrays _)
  have table := data.index.copy arrays
  have lFound : (r-l).log2 < w.length.log2+1 :=
    (Nat.log2_lt (by dsimp [r,l]; omega : r-l≠0)).mpr ((show r-l ≤ w.length by dsimp [r,l]; omega).trans_lt Nat.lt_log2_self)
  have entry := space.logs.get ⟨r-l,by dsimp [r,l]; omega⟩
  have val (i : ℕ) : heightAt w i < B := by
    have h := ((heights_ok w i _).mp (le_refl _)).1
    omega
  obtain ⟨v,query,answer⟩ := minimum_query (heightAt w) names.heights l r bounds.1 bounds.2 u lo hi space.stride (fun i _ => val i)
    width space.levels space.rows lFound entry space.powers table.heightMin
  have small : intervalMin (heightAt w) l r < B := by
    obtain ⟨i,_,_,atMin⟩ := range_attained (heightAt w) l r bounds.1
    rw [←atMin]; exact val i
  obtain ⟨t,report,bit⟩ := good_minimum_native v answer
    ((query.frame_var "threshold" (by change "threshold"∉(selectMin "heights").wvars; decide)).trans ((nos _ (by decide)).trans data.cutoff)) small tf one
  exact ⟨t,ends.seq (query.seq report),bit⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianThresholdMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def validWindow (right : Bool) (n base avail : ℕ) := base ≤ n ∧ (if right then base+avail ≤ n else avail ≤ base)
theorem range_predicate_native {B q base avail threshold amount : ℕ} (names : SuffixNames) (w : Word q) (right : Bool)
    (s : Env) (data : RangeEnvironment B names w base avail threshold s) (valid : validWindow right w.length base avail)
    (probe : s.vars "probeLength"=amount) (af : amount < B) (tf : threshold < B) (one : 1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (rangePredicate names right) s t 50 ∧
      t.vars "probeOk"=(rangeAnswer (heightAt w) right base avail threshold amount).toNat := by
  have cap := data.space.fits
  have availFit : avail < B := by cases right <;> simp [validWindow] at valid <;> omega
  have test := evalB_condLt (read_scalar data.room availFit) (read_scalar probe af)
  by_cases tooLarge : avail < amount
  · have set := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) (show 0 < B by omega))
    have run := Lax808846Proofs.Reasoning.Run.ite_true
      (d := .ite (.eq (.var "probeLength") (.lit 0)) (probeBit 1) (realRangeTest names right))
      (test.trans (congrArg some (by simp [tooLarge]))) set
    exact ⟨_,run.mono (by decide),by simp [rangeAnswer,Nat.not_le.mpr tooLarge]⟩
  · have legal := Nat.le_of_not_gt tooLarge
    have empty := evalB_condEq (read_scalar probe af) (evalB_lit (show 0 < B by omega))
    by_cases zero : amount=0
    · have set := Lax808846Proofs.Reasoning.Run.assign (x := "probeOk") (evalB_lit (σ := s) one)
      have inner := Lax808846Proofs.Reasoning.Run.ite_true (d := realRangeTest names right) (empty.trans (congrArg some (by simpa [zero]))) set
      have run := Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 0) (test.trans (congrArg some (by simp [tooLarge]))) inner
      exact ⟨_,run.mono (by decide),by simp [rangeAnswer,zero]⟩
    · have endpoints : scanLo right base amount < scanHi right base amount ∧ scanHi right base amount ≤ w.length := by
        cases right <;> simp [scanLo,scanHi,validWindow] at * <;> omega
      obtain ⟨t,actual,answer⟩ := real_range_native names w right s data valid.1 endpoints probe af tf one
      have inner := Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 1) (empty.trans (congrArg some (by simp [zero]))) actual
      have run := Lax808846Proofs.Reasoning.Run.ite_false (c := probeBit 0) (test.trans (congrArg some (by simp [tooLarge]))) inner
      exact ⟨t,run,by simpa [rangeAnswer,legal,zero] using answer⟩
theorem left_answer {v : ℕ → ℕ} {n k t : ℕ} (fit : k < n) {bound : ℕ}
    (spec : ∀ u,leftAllowed (heightKey v n) k u ↔ u ≤ bound) :
    rangeAnswer v false k k (v k+1) t=decide (t ≤ bound) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rangeAnswer,decide_eq_true_eq,scanLo,scanHi,Bool.false_eq_true,if_false]
  rw [←spec]
  by_cases zero : t=0
  · subst t
    constructor
    · intro _; exact ⟨Nat.zero_le _,fun i l h => False.elim (by omega)⟩
    · intro _; simp
  · by_cases small : t ≤ k
    · simp only [small,true_and,zero,false_or]
      exact (left_min_test v fit (by omega) small).symm
    · simp [small,leftAllowed]
theorem right_answer {v : ℕ → ℕ} {n k t : ℕ} (fit : k < n) {bound : ℕ}
    (spec : ∀ u,rightAllowed (heightKey v n) n k u ↔ u ≤ bound) :
    rangeAnswer v true (k+1) (n-(k+1)) (v k) t=decide (t ≤ bound) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rangeAnswer,decide_eq_true_eq,scanLo,scanHi,if_true]
  rw [←spec]
  by_cases zero : t=0
  · subst t
    constructor
    · intro _; exact ⟨by omega,fun i l h => False.elim (by omega)⟩
    · intro _; simp
  · by_cases small : t ≤ n-(k+1)
    · simp only [small,true_and,zero,false_or]
      exact (right_min_test v (by omega) (by omega : k+1+t ≤ n)).symm
    · have tooLarge : ¬ k+1+t ≤ n := by omega
      simp [small,rightAllowed,tooLarge]
theorem search_ready_native {B q base avail threshold target : ℕ} (names : SuffixNames) (w : Word q) (right : Bool) (s : Env)
    (data : RangeEnvironment B names w base avail threshold s) (valid : validWindow right w.length base avail)
    (targetFit : target ≤ w.length) (tf : threshold < B) (two : 2 < B)
    (rounds : s.vars "searchRounds"=w.length.log2+1) (power : s.vars "initialStride"=2^(w.length.log2+1))
    (scratchFit : w.length+2^(w.length.log2+1) < B)
    (result : ∀ amount,rangeAnswer (heightAt w) right base avail threshold amount=decide (amount ≤ target)) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (boundaryCode (rangePredicate names right)) s t (72*(w.length.log2+1)+10) ∧
      RangeEnvironment B names w base avail threshold t ∧ t.vars "searchBest"=target := by
  let P := RangeEnvironment B names w base avail threshold
  have close : ∀ u,P u → ∀ key∈searchScalars,∀ x,P (u.setVar key x) := by
    intro u env key mem x
    have free (a : String) (outside : a∉searchScalars) : a≠key := fun eq => outside (eq ▸ mem)
    have reg (a : String) (outside : a∉searchScalars) : (u.setVar key x).vars a=u.vars a := by simp [Env.setVar,free a outside]
    exact ⟨env.space.copy (reg _ (by decide)) (reg _ (by decide)) rfl rfl,env.index.copy (fun _ => rfl),
      (reg _ (by decide)).trans env.anchor,(reg _ (by decide)).trans env.room,(reg _ (by decide)).trans env.cutoff⟩
  let dummy : SuffixNames := ⟨"rank","starts","height","min"⟩
  have same (r : Bool) : (rangePredicate names r).wvars=(rangePredicate dummy r).wvars := by cases r <;> rfl
  have casesFrame : SearchFrame (rangePredicate names right) := by
    intro a mem; rw [same]; cases right <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;>
      rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  have check (u : Env) (env : P u) (m : ℕ) (probe : u.vars "probeLength"=m) (af : m < B) :
      ∃ t,Lax808846Proofs.Reasoning.Run B (rangePredicate names right) u t 50 ∧ P t ∧ t.vars "probeOk"=(decide (m ≤ target)).toNat := by
    obtain ⟨t,run,ok⟩ := range_predicate_native names w right u env valid probe af tf (by omega)
    have arrays : (rangePredicate names right).warrs=[] := by cases right <;> rfl
    have var (key : String) (needed : key∈["length","stride","boundaryBase","available","threshold"]) : t.vars key=u.vars key := by
      apply run.frame_var
      rw [same]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at needed
      rcases needed with rfl|rfl|rfl|rfl|rfl <;> cases right <;> decide
    exact ⟨t,run,⟨env.space.copy (var _ (by decide)) (var _ (by decide)) (run.frame_arr _ (by simp [arrays])) (run.frame_arr _ (by simp [arrays])),
      keep_tables env.index run arrays,(var _ (by decide)).trans env.anchor,(var _ (by decide)).trans env.room,(var _ (by decide)).trans env.cutoff⟩,
      by rwa [result] at ok⟩
  exact boundary_native _ P close casesFrame check s data rounds power (by omega) (targetFit.trans_lt Nat.lt_log2_self) data.space.levels two
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianCutMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def sideBase (right : Bool) (k : ℕ) := if right then k+1 else k
def sideRoom (right : Bool) (n k : ℕ) := if right then n-(k+1) else k
def sideThreshold (right : Bool) (d : ℕ) := if right then d else d+1
noncomputable def sideReach (right : Bool) (v : ℕ → ℕ) (n k : ℕ) := if right then rightReach v n k else leftReach v n k
theorem boundary_setup_native {B k n d : ℕ} (right : Bool) (s : Env) (loc : s.vars "cut"=k)
    (len : s.vars "length"=n) (height : s.vars "cutHeight"=d) (inside : k < n) (nf : n+1 < B) (df : d+1 < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (boundarySetup right) s t 10 ∧ t.vars "boundaryBase"=sideBase right k ∧
      t.vars "available"=sideRoom right n k ∧ t.vars "threshold"=sideThreshold right d := by
  cases right with
  | false =>
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "boundaryBase") (read_scalar loc (show k < B by omega))
    let a := s.setVar "boundaryBase" k
    have second := Lax808846Proofs.Reasoning.Run.assign (x := "available") (read_scalar (show a.vars "cut"=k by simpa [a] using loc) (show k < B by omega))
    let b := a.setVar "available" k
    have third := Lax808846Proofs.Reasoning.Run.assign (x := "threshold") (evalB_bin (op := .add)
      (read_scalar (show b.vars "cutHeight"=d by simpa [a,b] using height) (by omega)) (evalB_lit (show 1 < B by omega)) df)
    exact ⟨_,(first.seq (second.seq third)).mono (by decide),by simp [b,a,sideBase],by simp [b,sideRoom],by simp [sideThreshold]⟩
  | true =>
    have first := Lax808846Proofs.Reasoning.Run.assign (x := "boundaryBase") (evalB_bin (op := .add)
      (read_scalar loc (by omega)) (evalB_lit (show 1 < B by omega)) (show k+1 < B by omega))
    let a := s.setVar "boundaryBase" (k+1)
    have second := Lax808846Proofs.Reasoning.Run.assign (x := "available") (evalB_bin (op := .sub)
      (read_scalar (show a.vars "length"=n by simpa [a] using len) (by omega))
      (read_scalar (show a.vars "boundaryBase"=k+1 by simp [a]) (by omega)) (show n-(k+1) < B by omega))
    let b := a.setVar "available" (n-(k+1))
    have third := Lax808846Proofs.Reasoning.Run.assign (x := "threshold")
      (read_scalar (show b.vars "cutHeight"=d by simpa [a,b] using height) (show d < B by omega))
    exact ⟨_,first.seq (second.seq third),by simp [b,a,sideBase],by simp [b,sideRoom],by simp [sideThreshold]⟩
theorem scan_side_native {B q k : ℕ} (names : SuffixNames) (right : Bool) (w : Word q) (s : Env)
    (inside : k < w.length) (loc : s.vars "cut"=k) (height : s.vars "cutHeight"=heightAt w k)
    (space : QuerySpace B w.length s) (index : SuffixTables s w names)
    (rounds : s.vars "searchRounds"=w.length.log2+1) (power : s.vars "initialStride"=2^(w.length.log2+1))
    (two : 2 < B) (room : w.length+2^(w.length.log2+1) < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (scanSide names right) s t (cutSideTime w.length) ∧
      t.vars "searchBest"=sideReach right (heightAt w) w.length k := by
  let d := heightAt w k
  have val : d ≤ w.length := by have lim := ((heights_ok w k _).mp (le_refl _)).1; change heightAt w k ≤ _; omega
  have nf := space.fits
  obtain ⟨u,init,anchor,avail,cutoff⟩ := boundary_setup_native right s loc space.length height inside nf (by dsimp only [d] at val; omega)
  have mem : (boundarySetup right).warrs=[] := by cases right <;> rfl
  have regs (a : String) (free : a∉["boundaryBase","available","threshold"]) := init.frame_var a (by cases right <;> exact free)
  have env : RangeEnvironment B names w (sideBase right k) (sideRoom right w.length k) (sideThreshold right d) u :=
    ⟨space.copy (regs _ (by decide)) (regs _ (by decide)) (init.frame_arr _ (by simp [mem])) (init.frame_arr _ (by simp [mem])),
      keep_tables index init mem,anchor,avail,cutoff⟩
  have ab := reaches (heightAt w) inside
  have legal : validWindow right w.length (sideBase right k) (sideRoom right w.length k) := by
    cases right <;> simp [validWindow,sideBase,sideRoom] <;> omega
  have matchResult (m : ℕ) : rangeAnswer (heightAt w) right (sideBase right k) (sideRoom right w.length k) (sideThreshold right d) m=
      decide (m ≤ sideReach right (heightAt w) w.length k) := by
    cases right with
    | false => exact left_answer inside ab.2.2.1
    | true => exact right_answer inside ab.2.2.2
  have targetFit : sideReach right (heightAt w) w.length k ≤ w.length := by cases right <;> simp [sideReach] <;> omega
  have low : sideThreshold right d < B := by cases right <;> simp [sideThreshold] <;> omega
  obtain ⟨t,run,_,answer⟩ := search_ready_native names w right u env legal targetFit low two
    ((regs _ (by decide)).trans rounds) ((regs _ (by decide)).trans power) room matchResult
  exact ⟨t,init.seq run,answer⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CartesianCutTables
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
def cutInputs := ["length","stride","searchRounds","initialStride"]
def suffixBanks (names : SuffixNames) := [names.ranks,names.starts,names.heights,names.minimumRanks,"logs","powers"]
theorem read_cut_native {B q : ℕ} (names : SuffixNames) (w : Word q) (s : Env) (k : Fin w.length)
    (inside : s.vars "itemIndex"=k.val) (idx : SuffixTables s w names) (fit : w.length < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (readCut names) s t 5 ∧ t.vars "cut"=k.val ∧ t.vars "cutHeight"=heightAt w k.val := by
  let a := s.setVar "cut" k.val
  have word := ((heights_ok w k.val _).mp (le_refl _)).1
  have height : heightAt w k.val < B := by omega
  have cell := idx.heightMin 0 (Nat.zero_lt_succ _) (⟨k.val,k.isLt.trans (Nat.lt_succ_self _)⟩ : Fin (w.length+1))
  have entry : (a.arrs names.heights)[k.val]?=some (heightAt w k.val) := by simpa [a,minLevel,padded,k.isLt] using cell
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "cut") (read_scalar inside (k.isLt.trans fit))
  have second := Lax808846Proofs.Reasoning.Run.assign (x := "cutHeight")
    (evalB_get (read_scalar (show a.vars "itemIndex"=k.val by simpa [a] using inside) (k.isLt.trans fit)) entry height)
  exact ⟨_,first.seq second,by simp [a],by simp⟩
theorem reach_all_native {B q : ℕ} (names : SuffixNames) (right : Bool) (dst : String) (w : Word q) (s : Env)
    (space : QuerySpace B w.length s) (index : SuffixTables s w names)
    (rounds : s.vars "searchRounds"=w.length.log2+1) (power : s.vars "initialStride"=2^(w.length.log2+1))
    (two : 2 < B) (room : w.length+2^(w.length.log2+1) < B)
    (free : dst∉suffixBanks names) (capacity : w.length ≤ (s.arrs dst).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (reachAll names right dst) s t ((5+cutSideTime w.length+11)*w.length+6) ∧
      Window t dst w.length (fun k => sideReach right (heightAt w) w.length k.val) := by
  let fake : SuffixNames := ⟨"r","s","h","m"⟩
  have fixed : (reachKernel names right).wvars=(reachKernel fake right).wvars := by cases right <;> rfl
  have preserve : ∀ z∈cutInputs,z∉(reachKernel names right).wvars := by
    rw [fixed]
    intro z hz
    simp only [cutInputs,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl <;> cases right <;> decide
  have bound (i : Fin w.length) : sideReach right (heightAt w) w.length i.val < B := by
    have spec := reaches (heightAt w) i.isLt
    have nf := space.fits
    cases right <;> simp only [sideReach,if_false,if_true,Bool.false_eq_true] <;> omega
  apply computed_map s (reachKernel names right) dst "length" "searchBest" cutInputs _ space.length (by have := space.fits; omega) capacity
    (by decide) (by decide) preserve (by rw [fixed]; cases right <;> decide) (by cases right <;> rfl) bound
  intro k u counter frame
  have bank (z : String) (mem : z∈suffixBanks names) : u.arrs z=s.arrs z := frame.array z (fun eq => free (eq ▸ mem))
  have suff : SuffixTables u w names := ⟨index.rank.copy (bank _ (by simp [suffixBanks])),index.order.copy (bank _ (by simp [suffixBanks])),
    index.heightMin.copy (bank _ (by simp [suffixBanks])),index.rankMin.copy (bank _ (by simp [suffixBanks]))⟩
  obtain ⟨v,init,key,ht⟩ := read_cut_native (B := B) names w u k counter suff (Nat.lt_of_succ_lt space.fits)
  have arr (z : String) (mem : z∈suffixBanks names) : v.arrs z=s.arrs z :=
    (init.frame_arr z (by change z∉([] : List String); simp)).trans (bank z mem)
  have reg (z : String) (mem : z∈cutInputs) : v.vars z=s.vars z := by
    apply (init.frame_var z ?_).trans (frame.scalar z mem)
    simp only [cutInputs,List.mem_cons,List.not_mem_nil,or_false] at mem
    change z∉["cut","cutHeight"]
    rcases mem with rfl|rfl|rfl|rfl <;> decide
  have sp := space.copy (reg _ (by decide)) (reg _ (by decide)) (arr _ (by simp [suffixBanks])) (arr _ (by simp [suffixBanks]))
  have idx := keep_tables suff init (show (readCut names).warrs=[] from rfl)
  obtain ⟨t,go,result⟩ := scan_side_native names right w v k.isLt key ht sp idx
    ((reg _ (by decide)).trans rounds) ((reg _ (by decide)).trans power) two room
  exact ⟨t,init.seq go,result⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.VariableAlphabetIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning
private def sameStart (B : ℕ) (s : Env) (c d : Com) : Prop :=
  ∀ t k,BigStepB B c s t k → BigStepB B d s t k
private theorem sameStart.seq {B : ℕ} {s : Env} {c d : Com} (h : sameStart B s c d) (tail : Com) :
    sameStart B s (.seq c tail) (.seq d tail) := by
  intro t k run
  cases run with
  | seq a b => exact .seq (h _ _ a) b
theorem runtime_index_run {B q k : ℕ} {s t : Env} (alphabet : s.vars "alphabetPlusOne"=q+1)
    (exec : Lax808846Proofs.Reasoning.Run B (buildSuffixIndex q) s t k) :
    Lax808846Proofs.Reasoning.Run B runtimeIndex s t k := by
  have head : sameStart B s (.assign "radix" (.add (.var "length") (.lit (q+1))))
      (.assign "radix" (.add (.var "length") (.var "alphabetPlusOne"))) := by
    intro t j action
    cases action with
    | assign val => exact .assign (by simpa [Lax808846Proofs.Imp.Expr.evalB,alphabet] using val)
  obtain ⟨n,fit,run⟩ := exec
  have code : sameStart B s (buildSuffixIndex q) runtimeIndex := (((head.seq _).seq _).seq _).seq _
  exact ⟨n,fit,code t n run⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.PowersTableMachine
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
theorem powers_native {B n : ℕ} (s : Env) (len : s.vars "powerCount"=n) (small : n < B)
    (word : 2^n < B) (space : n ≤ (s.arrs "powers").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B powerCode s t (15*n+8) ∧ Window t "powers" n (fun i => 2^i.val) := by
  let I k (t : Env) := t.vars "index"=k ∧ t.vars "powerCount"=n ∧ t.vars "powValue"=2^k ∧
    n ≤ (t.arrs "powers").length ∧ ∀ j, j < k → (t.arrs "powers")[j]?=some (2^j)
  have one : 1 < B := (show 1 ≤ 2^n from Nat.one_le_two_pow).trans_lt word
  let base := s.setVar "powValue" 1
  have init : I 0 (base.setVar "index" 0) := ⟨by simp,by simpa [base] using len,by simp [base],space,fun _ h => by omega⟩
  have item k (lt : k < n) t (inv : I k t) :
      ∃ z, Lax808846Proofs.Reasoning.Run B powerBody t z 7 ∧ z.vars "index"=k ∧ I (k+1) (z.setVar "index" (k+1)) := by
    obtain ⟨idx,bound,prev,capacity,old⟩ := inv
    have nextFit : 2^(k+1) < B := (Nat.pow_le_pow_right (by decide) lt).trans_lt word
    have double : 2^(k+1)=2^k+2^k := by rw [pow_succ,Nat.mul_two]
    have here : 2^k < B := by rw [double] at nextFit; omega
    have wr := Lax808846Proofs.Reasoning.Run.store (a := "powers") (read_scalar idx (lt.trans small)) (read_scalar prev here)
      (lt.trans_le capacity)
    let a := t.setArr "powers" k (2^k)
    have read := read_scalar (show a.vars "powValue"=2^k from prev) here
    have step := Lax808846Proofs.Reasoning.Run.assign (x := "powValue") (evalB_bin (op := .add) read read (show 2^k+2^k < B by rwa [←double]))
    let z := a.setVar "powValue" (2^k+2^k)
    have run : Lax808846Proofs.Reasoning.Run B powerBody t z 7 := wr.seq step
    refine ⟨z,run,(run.frame_var _ (by decide)).trans idx,by simp,?_,?_,?_,?_⟩
    · simpa using (run.frame_var "powerCount" (by decide)).trans bound
    · simp [z,double]
    · change n ≤ (z.arrs "powers").length; rwa [array_length run]
    · intro j hj
      change (z.arrs "powers")[j]?=_
      have arr : z.arrs "powers"=(t.arrs "powers").set k (2^k) := by simp [z,a,Env.setArr]
      rw [arr]
      by_cases eq : k=j
      · subst j; exact List.getElem?_set_self (lt.trans_le capacity)
      · rw [List.getElem?_set_ne eq]; exact old j (by omega)
  obtain ⟨t,loop,last⟩ := for_range "index" "powerCount" powerBody I small (fun _ _ h => ⟨h.1,h.2.1⟩) item base init
  have start := Lax808846Proofs.Reasoning.Run.assign (x := "powValue") (evalB_lit (σ := s) one)
  exact ⟨t,(start.seq loop).mono (by change 2+(15*n+6) ≤ _; omega),last.2.2.2.1,fun i => last.2.2.2.2 i.val i.isLt⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.TextIndexTables
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM
open BackreferenceMatching.Automata.MatrixRAM
theorem text_tables_native {B n : ℕ} (s : Env) (len : s.vars "length"=n) (word : 2*(n+1)+1 < B)
    (room : 2*(n+1) ≤ (s.arrs "logs").length) (proom : n.log2+1 ≤ (s.arrs "powers").length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B prepTextTables s t (60*(n+1)+30) ∧ t.vars "textSize"=n ∧
      Window t "logs" (n+1) (fun i => i.val.log2) ∧ Window t "logs" (logCapacity n) (fun i => i.val.log2) ∧
      Window t "powers" (n.log2+1) (fun i => 2^i.val) := by
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "textSize") (read_scalar len (by omega : n < B))
  let a := s.setVar "textSize" n
  have inc := evalB_bin (op := .add) (read_scalar (show a.vars "length"=n by simpa [a] using len) (show n < B by omega))
    (evalB_lit (show 1 < B by omega)) (show n+1 < B by omega)
  have logSize := Lax808846Proofs.Reasoning.Run.assign (x := "logCount") (evalB_bin (op := .mul) (evalB_lit (show 2 < B by omega))
    inc (show 2*(n+1) < B by omega))
  let b := a.setVar "logCount" (2*(n+1))
  obtain ⟨v,go,logs⟩ := logs_native b (by simp [b]) (show 2*(n+1) < B by omega) (by omega) room
  have pre := first.seq (logSize.seq go)
  have lg := Nat.log2_le_self n
  have nread := read_scalar ((pre.frame_var "length" (by decide)).trans len) (show n < B by omega)
  have atN := evalB_get nread (logs.get ⟨n,by omega⟩) (show n.log2 < B by omega)
  have powers := Lax808846Proofs.Reasoning.Run.assign (x := "powerCount") (evalB_bin (op := .add) atN (evalB_lit (show 1 < B by omega))
    (show n.log2+1 < B by omega))
  let z := v.setVar "powerCount" (n.log2+1)
  have cap := log_capacity_le n
  obtain ⟨t,make,vals⟩ := powers_native z (by simp [z]) (show n.log2+1 < B by omega)
    (show 2^(n.log2+1) < B by change logCapacity n < B; omega) (by change _ ≤ (v.arrs "powers").length; rw [array_length pre]; exact proom)
  have post := powers.seq make
  have saved := logs.copy (post.frame_arr "logs" (by decide))
  have piece (r : ℕ) (hr : r ≤ 2*(n+1)) : Window t "logs" r (fun i => i.val.log2) :=
    ⟨hr.trans saved.size,fun i => saved.get ⟨i.val,i.isLt.trans_le hr⟩⟩
  have after := logSize.seq (go.seq post)
  exact ⟨t,(first.seq after).mono (by change 2+(6+(20*(2*(n+1))+6+(5+(15*(n.log2+1)+8)))) ≤ _; omega),
    (after.frame_var _ (by decide)).trans (by simp [a]),piece _ (by omega),piece _ cap,vals⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.RuntimeTextIndex
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM Automata.MatrixRAM
theorem prepare_index_native {B q : ℕ} (w : Word q) (s : Env) (input : Window s "letters" w.length (fun i => w[i.val].val))
    (len : s.vars "length"=w.length) (alp : s.vars "alphabetPlusOne"=q+1) (limits : IndexLimits B q w.length)
    (room : ∀ k,indexSpace q w.length ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B prepareIndex s t (indexCost q w.length) ∧ SuffixTables t w nativeNames ∧
      QuerySpace B w.length t ∧ Window t "logs" (logCapacity w.length) (fun i => i.val.log2) := by
  let n := w.length
  let R := n.log2+1
  have cap (k : String) : (R+1)*(n+1)+2*(n+1)+(q+n+1)+3 ≤ (s.arrs k).length := room k
  have lgn : n.log2 ≤ n := Nat.log2_le_self n
  obtain ⟨v,prep,_,logs,lookup,powers⟩ := text_tables_native s len limits.words
    (by have := cap "logs";change 2*(n+1) ≤ _;omega)
    (by have := cap "powers";change n.log2+1 ≤ _;omega)
  have after (k : String) : (R+1)*(n+1)+2*(n+1)+(q+n+1)+3 ≤ (v.arrs k).length := by rw [array_length prep];exact cap k
  have sp (k : String) : (R+1)*(n+1) ≤ (v.arrs k).length := by have := after k;omega
  have aux (k : String) : n+1 ≤ (v.arrs k).length := by have := after k;omega
  have memory : Space v n (radixBase w) (R+1) := ⟨aux _,by change q+n+1 ≤ _;have := after "hist";omega,
    fun k _ => (Nat.le_succ _).trans (aux k), (Nat.mul_le_mul_left (R+1) (Nat.le_succ _)).trans (sp _)⟩
  have nf := limits.words
  obtain ⟨t,build,idx,queries⟩ := build_suffix_index w v ((prep.frame_var _ (by decide)).trans len) (by omega) limits.keys limits.pairs
    (by change n.log2+1 < B;change 2*(n+1)+1 < B at nf;omega) limits.rows limits.jump (input.copy (prep.frame_arr _ (by decide)))
    logs powers memory (aux _) (aux _) (fun k _ => sp _) (aux _)
  have run := runtime_index_run ((prep.frame_var _ (by decide)).trans alp) build
  exact ⟨t,prep.seq run,idx,queries,lookup.copy (run.frame_arr _ (by decide))⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.CutIndexBuild
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine Repetition.IndexRAM
variable {q : ℕ}
theorem table_frame {Q B K : ℕ} {v : Word Q} {names : SuffixNames} {s t : Env} {c : Com} (idx : SuffixTables s v names)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c [] (suffixBanks names)=true) : SuffixTables t v names :=
  ⟨idx.rank.copy (preserve_arrays run safe _ (by simp [suffixBanks])),idx.order.copy (preserve_arrays run safe _ (by simp [suffixBanks])),
    idx.heightMin.copy (preserve_arrays run safe _ (by simp [suffixBanks])),idx.rankMin.copy (preserve_arrays run safe _ (by simp [suffixBanks]))⟩
theorem space_frame {B n K : ℕ} {s t : Env} {code : Com} (r : QuerySpace B n s) (run : Lax808846Proofs.Reasoning.Run B code s t K)
    (safe : preserves code ["length","stride"] ["logs","powers"]=true) : QuerySpace B n t :=
  r.copy (preserve_vars run safe _ (by decide)) (preserve_vars run safe _ (by decide)) (preserve_arrays run safe _ (by decide)) (preserve_arrays run safe _ (by decide))
theorem cut_seed_native {B n : ℕ} (s : Env) (qs : QuerySpace B n s) (pf : 2^(n.log2+1) < B) :
    ∃ t,Lax808846Proofs.Reasoning.Run B cutSeed s t 9 ∧ t.vars "searchRounds"=n.log2+1 ∧ t.vars "initialStride"=2^(n.log2+1) := by
  have nf := qs.fits
  have one : 1 < B := by omega
  have l := evalB_get (read_scalar qs.length (by omega : n < B)) (qs.logs.get ⟨n,by omega⟩) (show n.log2 < B by have := qs.levels;omega)
  have add := evalB_bin (op := .add) l (evalB_lit one) qs.levels
  have first := Lax808846Proofs.Reasoning.Run.assign (x := "searchRounds") add
  let v := s.setVar "searchRounds" (n.log2+1)
  have bit := evalB_bin (op := .shiftl) (evalB_lit (σ := v) one)
    (read_scalar (show v.vars "searchRounds"=n.log2+1 by simp [v]) qs.levels) (show 1*2^(n.log2+1) < B by simpa only [one_mul] using pf)
  have last := Lax808846Proofs.Reasoning.Run.assign (x := "initialStride") (bit.trans (congrArg some (one_mul _)))
  exact ⟨_,first.seq last,by simp [v],by simp⟩
theorem take_snapshot_native {B : ℕ} (w : Word q) (s : Env) (idx : SuffixTables s w nativeNames) (qs : QuerySpace B w.length s)
    (room : ∀ bank,w.length+1 ≤ (s.arrs bank).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B takeCutSnapshot s t (24*(w.length+1)+14) ∧
      Window t "cutStarts" (w.length+1) (fun i => startAt w i.val) ∧ Window t "cutHeights" w.length (fun i => heightAt w i.val) := by
  have nf := qs.fits
  have h : Window s "heightMin" w.length (fun i => heightAt w i.val) := by
    refine ⟨(Nat.le_succ _).trans (room _),?_⟩
    intro i
    have entry := idx.heightMin 0 (Nat.zero_lt_succ _) (⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩ : Fin (w.length+1))
    simpa [nativeNames,minLevel,padded,i.isLt] using entry
  obtain ⟨v,first,hv⟩ := copy_range (B := B) (dstName := "cutHeights") (by decide) h
    (fun i => by have := ((heights_ok w i.val _).mp (le_refl _)).1;omega) qs.length (by omega) ((Nat.le_succ _).trans (room _))
  have len := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar ((first.frame_var _ (by decide)).trans qs.stride) nf)
  let a := v.setVar "length" (w.length+1)
  have prep := first.seq len
  have order := idx.order.copy (prep.frame_arr _ (by decide))
  obtain ⟨t,more,arr⟩ := copy_range (B := B) (srcName := "starts") (dstName := "cutStarts") (by decide) order
    (fun i => (start_fits w i.val).trans_lt (by omega)) (show a.vars "length"=w.length+1 by simp [a]) nf (by rw [array_length prep];exact room _)
  have endRun := len.seq more
  exact ⟨t,(first.seq endRun).mono (by change _+(2+_) ≤ _;omega),arr,hv.copy (endRun.frame_arr _ (by decide))⟩
theorem make_cuts_native {B : ℕ} (w : Word q) (s : Env) (idx : SuffixTables s w nativeNames) (qs : QuerySpace B w.length s)
    (two : 2 < B) (jump : w.length+2^(w.length.log2+1) < B) (room : ∀ k,w.length+1 ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B makeCuts s t (cutIndexTime w.length) ∧ CutTables t w := by
  obtain ⟨v,seed,rounds,stride⟩ := cut_seed_native s qs (by omega)
  have vq := space_frame qs seed (by decide)
  have vi := table_frame idx seed (by decide)
  obtain ⟨u,left,ls⟩ := reach_all_native nativeNames false "cutLeft" w v vq vi rounds stride two jump (by decide)
    (by rw [array_length seed];exact (Nat.le_succ _).trans (room _))
  have uq := space_frame vq left (by decide)
  have ui := table_frame vi left (by decide)
  have pre := seed.seq left
  obtain ⟨z,right,rs⟩ := reach_all_native nativeNames true "cutRight" w u uq ui ((left.frame_var _ (by decide)).trans rounds)
    ((left.frame_var _ (by decide)).trans stride) two jump (by decide) (by rw [array_length pre];exact (Nat.le_succ _).trans (room _))
  have reachesDone := pre.seq right
  obtain ⟨t,copy,order,height⟩ := take_snapshot_native w z (table_frame ui right (by decide)) (space_frame uq right (by decide))
    (fun k => by rw [array_length reachesDone];exact room k)
  have rest := right.seq copy
  exact ⟨t,(seed.seq (left.seq rest)).mono (by unfold cutIndexTime;omega),order,height,ls.copy (rest.frame_arr _ (by decide)),rs.copy (copy.frame_arr _ (by decide))⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.CutScanCost
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open BoundaryHistory
variable {q : ℕ}
def orientedText (back : Bool) (w : Word q) := if back then w.reverse else w
@[simp] theorem oriented_length (back : Bool) (w : Word q) : (orientedText back w).length=w.length := by cases back <;> simp [orientedText]
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.JobTextSource
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata.MatrixRAM Repetition.IndexRAM
variable {q : ℕ}
def sourceBanks := ["sourceLetters","sourceReverse"]
theorem TextSource.frame {s t : Env} {w : Word q} {B K : ℕ} {c : Com} (h : TextSource s w)
    (run : Lax808846Proofs.Reasoning.Run B c s t K) (safe : preserves c ["originalLength"] sourceBanks=true) : TextSource t w :=
  ⟨(preserve_vars run safe _ (by decide)).trans h.length,h.forward.copy (preserve_arrays run safe _ (by decide)),
    h.backward.copy (preserve_arrays run safe _ (by decide))⟩
theorem orient_text_native {B : ℕ} (back : Bool) (w : Word q) (s : Env) (src : TextSource s w) (fit : w.length < B) (alph : q < B)
    (room : ∀ k,w.length ≤ (s.arrs k).length) :
    let v := orientedText back w
    ∃ t,Lax808846Proofs.Reasoning.Run B (orientText back) s t (24*w.length+16) ∧ t.vars "length"=v.length ∧ t.vars "textSize"=v.length ∧
      Window t "letters" v.length (fun i => v[i.val].val) ∧ Window t "gapText" v.length (fun i => v[i.val].val) := by
  intro v
  have equal : v.length=w.length := oriented_length ..
  have raw : Window s (sourceName back) v.length (fun i => v[i.val].val) := by cases back <;> first | exact src.forward | exact src.backward
  have n := Lax808846Proofs.Reasoning.Run.assign (x := "length") (read_scalar src.length fit)
  let a := s.setVar "length" w.length
  have m := Lax808846Proofs.Reasoning.Run.assign (x := "textSize") (read_scalar (show a.vars "originalLength"=w.length by simpa [a] using src.length) fit)
  let u := a.setVar "textSize" w.length
  have set := n.seq m
  have cap : v.length < B := equal ▸ fit
  have vf (i : Fin v.length) := v[i.val].isLt.trans alph
  have len : u.vars "length"=v.length := by simp [u,a,equal]
  obtain ⟨z,one,l⟩ := copy_range (B := B) (dstName := "letters") (by cases back <;> decide) (raw.copy (set.frame_arr _ (by simp [Com.warrs])))
    vf len cap (by rw [equal];exact room _)
  obtain ⟨t,two,g⟩ := copy_range (B := B) (dstName := "gapText") (by decide) l vf ((one.frame_var _ (by cases back <;> decide)).trans len)
    cap (by rw [array_length one,equal];exact room _)
  have both := one.seq two
  exact ⟨t,(n.seq (m.seq both)).mono (by change 2+(2+((12*v.length+6)+(12*v.length+6))) ≤ _;rw [equal];omega),
    (both.frame_var _ (by cases back <;> decide)).trans len,(both.frame_var _ (by cases back <;> decide)).trans (by simp [u,equal]),
    l.copy (two.frame_arr _ (by decide)),g⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

-- BackreferenceMatching.GridPreparation
section
namespace BackreferenceMatching.SubstringIndex.RadixMachine
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.Automata.MatrixRAM
open BackreferenceMatching.Repetition
theorem grid_preparation_native {B C q : ℕ} (w : Word q) (s : Env) (limits : GridLimits B C q w.length)
    (length : s.vars "length"=w.length) (letters : Window s "letters" w.length (fun i => w[i.val].val)) (room : ∀ name,C ≤ (s.arrs name).length) :
    ∃ t, Lax808846Proofs.Reasoning.Run B (gridPreparation q) s t (gridTime q w.length) ∧
      t.vars "textSize"=w.length ∧ Window t "logs" (logCapacity w.length) (fun i => i.val.log2) ∧
      RecordBuffer t (records (suffixPowerIndex w)) := by
  let n := w.length
  have lg := Nat.log2_le_self w.length
  have word := limits.doubled
  have count := limits.count
  obtain ⟨u,tables,size,logs,wide,powers⟩ := text_tables_native s length word (limits.logSpace.trans (room _))
    (by apply le_trans _ (room _); have h := limits.logSpace; omega)
  have len := (tables.frame_var _ (by decide)).trans length
  obtain ⟨v,build,front,back,space⟩ := dual_index_native (C := C) w u len (by omega) limits.radix limits.radix2
    (by omega) limits.rows limits.jump (letters.copy (tables.frame_arr _ (by decide))) logs powers
    (fun name => by rw [array_length tables]; exact room name) limits.rowSpace limits.radixSpace
  have start := tables.seq build
  obtain ⟨t,enumerate,records,_⟩ := enumerate_native w v ⟨space,front,back⟩ (by omega) count
    (fun name _ => by rw [array_length start]; exact limits.records.trans (room name))
  have after := build.seq enumerate
  have preserve (name : String) (h : name∉(Com.seq (dualIndex 0) enumerateCode).warrs) := after.frame_arr name h
  exact ⟨t,(tables.seq after).mono (by unfold gridTime; omega),
    (after.frame_var "textSize" (by change "textSize"∉(Com.seq (dualIndex 0) enumerateCode).wvars; decide)).trans size,
    wide.copy (preserve _ (by decide)),records⟩
end BackreferenceMatching.SubstringIndex.RadixMachine
end

-- BackreferenceMatching.BranchTextTables
section
namespace BackreferenceMatching.SubstringIndex.ContextQueries.Native
open Lax808846Proofs.Imp Lax808846Proofs.Reasoning BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine
open Automata Automata.MatrixRAM Repetition Repetition.IndexRAM
variable {q : ℕ}
theorem OriginalSuffix.frame {B K : ℕ} {s t : Env} {c : Com} {w : Word q} (h : OriginalSuffix s w) (run : Lax808846Proofs.Reasoning.Run B c s t K)
    (safe : preserves c [] (suffixBanks nativeNames)=true) : OriginalSuffix t w :=
  ⟨table_frame h.index run safe,h.logs.copy (preserve_arrays run safe _ (by decide)),h.powers.copy (preserve_arrays run safe _ (by decide))⟩
set_option maxRecDepth 30000 in
theorem prepare_index_correct {B cap : ℕ} (w : Word q) (s : Env) (snap : TextSource s w) (len : s.vars "length"=w.length)
    (letter : Window s "letters" w.length (fun i => w[i.val].val)) (grid : GridLimits B cap q w.length) (idx : IndexLimits B q w.length)
    (space : indexSpace q w.length ≤ cap) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareBase q) s t (baseTime q w.length) ∧ BaseText t w ∧ OriginalSuffix t w := by
  have nf := grid.doubled
  have qf := grid.radix
  have fit (k : String) : w.length+1 ≤ (s.arrs k).length := (show w.length+1 ≤ cap by have := grid.logSpace;omega).trans (room k)
  obtain ⟨u,enumerate,_,_,power⟩ := grid_preparation_native w s grid len letter room
  have us := snap.frame enumerate (by change preserves (gridPreparation 0) ["originalLength"] sourceBanks=true;decide)
  obtain ⟨v,load,vlen,_,vword,_⟩ := orient_text_native (B := B) false w u us (by omega) (by omega) (fun k => by rw [array_length enumerate];have := fit k;omega)
  have alp := Lax808846Proofs.Reasoning.Run.assign (x := "alphabetPlusOne") (evalB_lit (σ := v) (show q+1 < B by omega))
  let a := v.setVar "alphabetPlusOne" (q+1)
  have before := enumerate.seq (load.seq alp)
  obtain ⟨z,build,index,qs,logs⟩ := prepare_index_native w a (vword.setVar "alphabetPlusOne" (q+1))
    (by simpa [a,orientedText] using vlen) (by simp [a]) idx (fun k => by rw [array_length before];exact space.trans (room _))
  have cum := before.seq build
  obtain ⟨t,cuts,compact⟩ := make_cuts_native w z index qs (by omega) idx.jump (fun k => by rw [array_length cum];exact fit k)
  have last := load.seq (alp.seq (build.seq cuts))
  have all := enumerate.seq last
  let tail0 := Com.seq (orientText false) (.seq (.assign "alphabetPlusOne" (.lit 1)) (.seq prepareIndex makeCuts))
  have prow := power.frame (last.frame_var _ (by change "numRecords"∉tail0.wvars;decide))
    (preserve_arrays last (regs := []) (banks := recordBanks) (by change preserves tail0 [] recordBanks=true;decide))
  have endSrc := us.frame last (by change preserves tail0 ["originalLength"] sourceBanks=true;decide)
  exact ⟨t,all.mono (by change _+(_+(2+(_+_))) ≤ _;unfold baseTime;omega),⟨endSrc,compact,prow⟩,
    (show OriginalSuffix z w from ⟨index,logs,qs.powers⟩).frame cuts (by decide)⟩
end BackreferenceMatching.SubstringIndex.ContextQueries.Native
end

end


open BackreferenceMatching BackreferenceMatching.ArrayRAM BackreferenceMatching.SubstringIndex.RadixMachine BackreferenceMatching.SubstringIndex.ContextQueries.Native BackreferenceMatching.Automata BackreferenceMatching.Automata.MatrixRAM BackreferenceMatching.Repetition BackreferenceMatching.Repetition.IndexRAM Lax808846Proofs.Imp Lax808846Proofs.Reasoning
theorem solution {q B cap : ℕ} (w : Word q) (s : Env) (snap : TextSource s w) (len : s.vars "length"=w.length)
    (letter : Window s "letters" w.length (fun i => w[i.val].val)) (grid : GridLimits B cap q w.length) (idx : IndexLimits B q w.length)
    (space : indexSpace q w.length ≤ cap) (room : ∀ k,cap ≤ (s.arrs k).length) :
    ∃ t,Lax808846Proofs.Reasoning.Run B (prepareBase q) s t (baseTime q w.length) ∧ BaseText t w ∧ OriginalSuffix t w :=
  BackreferenceMatching.SubstringIndex.ContextQueries.Native.prepare_index_correct w s snap len letter grid idx space room
