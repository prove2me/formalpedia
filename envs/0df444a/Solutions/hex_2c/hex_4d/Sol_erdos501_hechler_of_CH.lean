-- Prove2me | solution 1 for erdos501_hechler_of_CH
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T21:48:21.378923+00:00
-- url     : https://prove2.me/submissions/877c637f-bd8c-4934-8680-f024b42025f6

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Analysis.Real.Cardinality

/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

# First question of Erdős #501 — Hechler's counterexample under `CH`

Under `CH` there is a family `(A x)_{x ∈ ℝ}` of bounded (indeed countable, hence
null) sets with no infinite independent set (S. H. Hechler, *Directed graphs
over topological spaces: some set theoretical aspects*, Israel J. Math. 11
(1972) 231–248).

Construction.  `CH` gives `#ℝ = ℵ₁`, hence a bijection `e : ℝ ≃ ω₁` (as
`(ℵ₁).ord.ToType`); every initial segment `{y | e y < e x}` is countable.  Put

  `A x = {y | e y < e x ∧ |y| ≤ |x| + 1}`.

If `X` were infinite and independent, then for the `e`-least element `m` of any
nonempty `Y ⊆ X` and every other `y ∈ Y` independence forces `|y| + 1 < |m|`
(since `m ∉ A y` and `e m < e y`).  Removing minima repeatedly gives, for every
`n`, an infinite `Y ⊆ X` with `|y| + n ≤ |m₀|` on `Y` (`m₀` the least element of
`X`), which is absurd for `n > |m₀|`.

This is the file `Hechler501FC_master.lean` of the 2026‑08‑16/17 session,
re-derived here at the unified pin; the delivered version may replace it.
The statement is the right-hand side of `formal-conjectures`'
`erdos_501.variants.hechler_CH`.
-/

open MeasureTheory Set
open scoped Cardinal

universe u

namespace Erdos501

/-- Hechler (1972): under `CH` there is a family of bounded null sets
`A : ℝ → Set ℝ` with no infinite independent set. -/
theorem hechler_of_CH (hCH : (ℵ₁ : Cardinal.{u}) = 𝔠) :
    ∃ (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) ∧
      (∀ x, volume.toOuterMeasure (A x) < 1) ∧
      ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y) := by
  -- `CH` in universe `0`, and `#ℝ = ℵ₁`.
  have hCH0 : (ℵ₁ : Cardinal.{0}) = 𝔠 := by
    have h : (ℵ₁ : Cardinal.{u}) = Cardinal.lift.{u} (𝔠 : Cardinal.{0}) := by
      rw [Cardinal.lift_continuum]; exact hCH
    exact Cardinal.aleph_one_eq_lift.mp h
  have hR : #ℝ = #((ℵ₁ : Cardinal.{0}).ord.ToType) := by
    rw [Cardinal.mk_real, Cardinal.mk_ord_toType, hCH0]
  -- A well-ordering of `ℝ` of type `ω₁`.
  obtain ⟨e⟩ : Nonempty (ℝ ≃ (ℵ₁ : Cardinal.{0}).ord.ToType) := Cardinal.eq.mp hR
  -- Initial segments of `ω₁` are countable.
  have hIio : ∀ i : (ℵ₁ : Cardinal.{0}).ord.ToType, (Iio i).Countable := by
    intro i
    have h := Cardinal.mk_Iio_lt i (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType] at h
    exact Cardinal.le_aleph0_iff_set_countable.mp (Cardinal.lt_aleph_one_iff.mp h)
  -- The family.
  set A : ℝ → Set ℝ := fun x => {y | e y < e x ∧ |y| ≤ |x| + 1} with hA
  refine ⟨A, ?_, ?_, ?_⟩
  · -- bounded
    intro x
    refine (Metric.isBounded_Icc (-(|x| + 1)) (|x| + 1)).subset ?_
    intro y hy
    exact abs_le.mp hy.2
  · -- countable, hence null; in particular outer measure `< 1`
    intro x
    have hc : (A x).Countable :=
      ((hIio (e x)).preimage e.injective).mono (fun y hy => hy.1)
    show volume (A x) < 1
    rw [hc.measure_zero volume]
    exact zero_lt_one
  · -- no infinite independent set
    rintro ⟨X, hXinf, hXind⟩
    have wf : WellFounded (fun a b : ℝ => e a < e b) := InvImage.wf e wellFounded_lt
    -- The `e`-least element of a nonempty `Y ⊆ X` dominates the rest by more than `1`.
    have key : ∀ Y : Set ℝ, Y ⊆ X → ∀ hY : Y.Nonempty,
        ∀ y ∈ Y, y ≠ wf.min Y hY → |y| + 1 < |wf.min Y hY| := by
      intro Y hYX hY y hy hne
      have hmin : wf.min Y hY ∈ Y := wf.min_mem Y hY
      have h1 : ¬ e y < e (wf.min Y hY) := wf.not_lt_min Y hy
      have h2 : e (wf.min Y hY) < e y :=
        lt_of_le_of_ne (not_lt.mp h1) (fun h => hne (e.injective h).symm)
      have h3 : wf.min Y hY ∉ A y := hXind (hYX hmin) (hYX hy) hne.symm
      simp only [hA, mem_ofPred_eq, not_and, not_le] at h3
      exact h3 h2
    -- Iterate: for every `n` there is an infinite `Y ⊆ X` with `|y| + n ≤ |m|` on `Y`.
    set m := wf.min X hXinf.nonempty with hm
    have claim : ∀ n : ℕ, ∃ Y : Set ℝ, Y ⊆ X ∧ Y.Infinite ∧ ∀ y ∈ Y, |y| + n ≤ |m| := by
      intro n
      induction n with
      | zero =>
        refine ⟨X, subset_rfl, hXinf, fun y hy => ?_⟩
        by_cases hym : y = m
        · subst hym; simp
        · have := key X subset_rfl hXinf.nonempty y hy hym
          push_cast
          linarith
      | succ n ih =>
        obtain ⟨Y, hYX, hYinf, hY⟩ := ih
        have hYne : Y.Nonempty := hYinf.nonempty
        refine ⟨Y \ {wf.min Y hYne}, fun y hy => hYX hy.1,
          hYinf.sdiff (finite_singleton _), fun y hy => ?_⟩
        have hne : y ≠ wf.min Y hYne := fun h => hy.2 (h ▸ mem_singleton _)
        have h1 := key Y hYX hYne y hy.1 hne
        have h2 := hY _ (wf.min_mem Y hYne)
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt |m|
    obtain ⟨Y, -, hYinf, hY⟩ := claim n
    obtain ⟨y, hy⟩ := hYinf.nonempty
    have := hY y hy
    linarith [abs_nonneg y]

end Erdos501
theorem _root_.solution :
    ((ℵ₁ : Cardinal.{u}) = 𝔠) →
    ∃ (A : ℝ → Set ℝ),
      (∀ x, Bornology.IsBounded (A x)) ∧
      (∀ x, volume.toOuterMeasure (A x) < 1) ∧
      ¬ ∃ X : Set ℝ, X.Infinite ∧ X.Pairwise (fun x y => x ∉ A y) := by
  exact Erdos501.hechler_of_CH


/-
Copyright (c) 2026 Elliot Glazer. Adapted from https://github.com/elliotglazer/erdos501/blob/218d1c1e46f77d4db80e566d1721782e85b94a17/Erdos501/Hechler.lean. Changes: inline the referenced program and wrap it for the exact target.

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
