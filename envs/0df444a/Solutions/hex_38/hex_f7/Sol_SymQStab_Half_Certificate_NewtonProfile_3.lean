-- Prove2me | solution 1 for SymQStab.Half.Certificate.NewtonProfile_3
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:07.057374+00:00
-- url     : https://prove2.me/submissions/a4bfef40-82bb-4c90-b749-7650555f8cdc


/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Adapted the released assembly to use the registered certificate lemmas.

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
import Theorems.hex_29.hex_cc.Thm_SymQStab_Half_Certificate_NewtonProfile_1
import Theorems.hex_be.hex_ea.Thm_SymQStab_Half_Certificate_NewtonProfile_2
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

private theorem erfInt_47_100_bounds : 43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.1

private theorem erfInt_two_lt_nine_tenths : erfInt_real_aux 2 < 9 / 10 := SymQStab.Half.Certificate.NewtonProfile_1.2.2.1

private theorem exp_neg_ge_of_le_37_10 : ∀ {u : ℝ} (hu : u ≤ 37 / 10), (1 / 64 : ℝ) ≤ Real.exp (-u) := SymQStab.Half.Certificate.NewtonProfile_1.1

private theorem erf_rat_bound_ge3 : ∀ (m1 : ℕ) (hm : 3 ≤ m1), (2 * m1 - 1) * 21 ≤ 5 * ((2 * m1 + 1) * m1) := SymQStab.Half.Certificate.NewtonProfile_2.1

private theorem nat_div_eq : ∀ (x y : ℕ), Nat.div x y = x / y := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.2.2.1

private theorem nat_shl_eq : ∀ (x n : ℕ), Nat.shiftLeft x n = x * 2 ^ n := SymQStab.Half.Certificate.NewtonProfile_1.2.2.2.2.2.2.2.2.1

theorem brecLoop_add {α : Type} (step : Nat → α → α) (a b : Nat) (acc : α) :
    brecLoop step (a + b) acc =
      brecLoop step a (brecLoop (fun k => step (a + k)) b acc) := by
  induction b generalizing acc with
  | zero => simp [brecLoop_zero]
  | succ b ih => rw [Nat.add_succ, brecLoop_succ, brecLoop_succ, ih]

private def exp60StepFn (u60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul u60 acc) (Nat.shiftLeft (k + 1) 60))

private theorem expNeg60Loop_eq_brecLoop (u60 t acc : Nat) :
    expNeg60Loop u60 t acc = brecLoop (exp60StepFn u60) t acc := by
  have hf : expNeg60Loop._f u60 = brecLoop._f (exp60StepFn u60) := by
    funext x f a; cases x <;> rfl
  delta expNeg60Loop brecLoop; rw [hf]

private def erfQ60StepFn (w60 : Nat) (k : Nat) (acc : Nat) : Nat :=
  let m := k + 1
  let num := 2 * m - 1
  let den := (2 * m + 1) * m
  Nat.sub (Nat.shiftLeft 1 60)
    (Nat.div (Nat.mul (Nat.mul w60 num) acc) (Nat.shiftLeft den 60))

private theorem erfQ60Loop_eq_brecLoop (w60 t acc : Nat) :
    erfQ60Loop w60 t acc = brecLoop (erfQ60StepFn w60) t acc := by
  have hf : erfQ60Loop._f w60 = brecLoop._f (erfQ60StepFn w60) := by
    funext x f a; cases x <;> rfl
  delta erfQ60Loop brecLoop; rw [hf]

private theorem nat_fp60_step {num60 den acc : ℕ} (hden : 0 < den)
    (hbound : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) ≤ 1) :
    Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) ≤ 2 ^ 60 ∧
    |(Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60)) : ℝ) / 2 ^ 60 -
      (1 - ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 := by
  set out := Nat.sub (Nat.shiftLeft 1 60) (Nat.div (Nat.mul num60 acc) (Nat.shiftLeft den 60))
  have hs60 : Nat.shiftLeft 1 60 = 2 ^ 60 := by rw [nat_shl_eq, Nat.one_mul]
  have hd60 : Nat.shiftLeft den 60 = den * 2 ^ 60 := nat_shl_eq den 60
  have hd_pos : 0 < den * 2 ^ 60 := Nat.mul_pos hden (by positivity)
  have hdR_pos : (0 : ℝ) < (den : ℝ) * 2 ^ 60 := by
    have : ((den * 2 ^ 60 : ℕ) : ℝ) = (den : ℝ) * 2 ^ 60 := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← this]; exact_mod_cast hd_pos
  have hS60 : (0 : ℝ) < 2 ^ 60 := by positivity
  set q := (num60 * acc) / (den * 2 ^ 60)
  have hq1 := Nat.div_mul_le_self (num60 * acc) (den * 2 ^ 60)
  have hq2 := Nat.lt_div_mul_add (a := num60 * acc) (b := den * 2 ^ 60) hd_pos
  have hq1R : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (num60 : ℝ) * acc := by
    have hcast : ((q * (den * 2 ^ 60) : ℕ) : ℝ) ≤ ((num60 * acc : ℕ) : ℝ) := by exact_mod_cast hq1
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] at hcast
  have hq2R : (num60 : ℝ) * acc < ((q : ℝ) + 1) * ((den : ℝ) * 2 ^ 60) := by
    have hcast : ((num60 * acc : ℕ) : ℝ) < ((q * (den * 2 ^ 60) + den * 2 ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast hq2
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
    linarith
  have hprod_le : (num60 : ℝ) * acc ≤ ((den : ℝ) * 2 ^ 60) * 2 ^ 60 := by
    have : ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) =
        ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by ring
    rw [← this, div_le_one (by positivity)] at hbound
    exact hbound
  have hq_le : q ≤ 2 ^ 60 := by
    have h1 : (q : ℝ) * ((den : ℝ) * 2 ^ 60) ≤ (2 ^ 60 : ℝ) * ((den : ℝ) * 2 ^ 60) := by linarith
    have h2 : (q : ℝ) ≤ ((2 ^ 60 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact le_of_mul_le_mul_right h1 hdR_pos
    exact_mod_cast h2
  have hout_eq : out = 2 ^ 60 - q := by
    dsimp only [out, q]
    rw [hs60, hd60, Nat.mul_eq, nat_div_eq, Nat.sub_eq]
  refine ⟨by rw [hout_eq]; exact Nat.sub_le _ _, ?_⟩
  rw [hout_eq, Nat.cast_sub hq_le, Nat.cast_pow, Nat.cast_ofNat]
  have hq_div_le : (q : ℝ) / 2 ^ 60 ≤ ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) =
      ((num60 : ℝ) * acc) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by ring]
    rw [div_le_div_iff₀ hS60 (mul_pos hdR_pos hS60)]
    linarith
  have hq_div_ge : ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 ≤
      (q : ℝ) / 2 ^ 60 := by
    rw [show ((num60 : ℝ) / ((den : ℝ) * 2 ^ 60)) * ((acc : ℝ) / 2 ^ 60) - 1 / 2 ^ 60 =
      (((num60 : ℝ) * acc) - (den : ℝ) * 2 ^ 60) / (((den : ℝ) * 2 ^ 60) * 2 ^ 60) by field_simp]
    rw [div_le_div_iff₀ (mul_pos hdR_pos hS60) hS60]
    linarith
  rw [show ((2 : ℝ) ^ 60 - q) / 2 ^ 60 = 1 - (q : ℝ) / 2 ^ 60 by ring]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem pow_div_factorial_anti {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b) :
    w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    have hm' : a ≤ m := hm
    refine le_trans ?_ ih
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm1 : (4 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ m + 1)
    have h1 : w / ((m : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (hw.trans hm1)
    have heq : (w ^ m * w) / (((m : ℝ) + 1) * (m.factorial : ℝ)) =
        (w ^ m / (m.factorial : ℝ)) * (w / ((m : ℝ) + 1)) := by
      rw [div_mul_div_comm, mul_comm (m.factorial : ℝ)]
    rw [heq]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)

private theorem fp_horner_err_step {a' c a t E E' C : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ C)
    (hstep : |a' - (1 - c * a)| ≤ 1 / 2 ^ 60)
    (herr : |a - t| ≤ E)
    (hbound : 1 / 2 ^ 60 + C * E ≤ E') :
    |a' - (1 - c * t)| ≤ E' := by
  have hid : a' - (1 - c * t) = (a' - (1 - c * a)) + (-(c * (a - t))) := by ring
  rw [hid]
  have htri := abs_add_le (a' - (1 - c * a)) (-(c * (a - t)))
  rw [abs_neg, abs_mul, abs_of_nonneg hc0] at htri
  have hmul : c * |a - t| ≤ C * E := mul_le_mul hc herr (abs_nonneg _) (hc0.trans hc)
  linarith

private theorem fp_cond_of_tail_prod {c a t E P : ℝ}
    (hc0 : 0 ≤ c) (hc : c ≤ 4) (ht : c * t ≤ P) (herr : |a - t| ≤ E)
    (hPE : P + 4 * E ≤ 1) : c * a ≤ 1 := by
  have h1 : a ≤ t + E := by linarith [(abs_le.mp herr).2]
  have h2 : c * a ≤ c * (t + E) := mul_le_mul_of_nonneg_left h1 hc0
  have h3 : c * E ≤ 4 * E := mul_le_mul_of_nonneg_right hc (le_trans (abs_nonneg _) herr)
  linarith

theorem expNeg60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m0, rfl⟩ : ∃ m0, n = 3 + m0 := ⟨n - 3, by omega⟩
  have hm0 : 9 ≤ m0 := by omega
  rw [expNeg60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - expTail w (3 + j) m| ≤ 15 / 2 ^ 60 →
      brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => exp60StepFn w60 (3 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        expTail w 3 (j + m)| ≤ 15 / 2 ^ 60 := by
    intro j
    induction j with
    | zero =>
      intro m acc hacc herr
      simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      have hk4 : (4 : ℝ) ≤ (3 + j : ℕ) + 1 := by
        have : 4 ≤ (3 + j) + 1 := by omega
        exact_mod_cast this
      have hr_eq : (w60 : ℝ) / (((3 + j + 1 : ℕ) : ℝ) * 2 ^ 60) =
          w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) := by
        rw [← hw_def, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_inv, ← div_eq_mul_inv]
        ring
      have hr_le : w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 37 / 40 := by
        have h1 : (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ 1 / 4 := by
          rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hk4
        calc w * (((3 + j : ℕ) + 1 : ℝ)⁻¹) ≤ (37 / 10) * (1 / 4) :=
            mul_le_mul hw h1 (by positivity) (by norm_num)
          _ = 37 / 40 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step (num60 := w60) (den := 3 + j + 1) (acc := acc)
        (by omega) (by
          rw [hr_eq]
          calc (w * (((3 + j : ℕ) + 1 : ℝ)⁻¹)) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 40) * 1 := mul_le_mul hr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      have herr_next : |(exp60StepFn w60 (3 + j) acc : ℝ) / 2 ^ 60 - expTail w (3 + j) (m + 1)| ≤
          15 / 2 ^ 60 := by
        rw [← expTail_step]
        exact fp_horner_err_step (mul_nonneg hw0 (by positivity)) hr_le
          hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc3_le, hacc3_err⟩ := hhi m0 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, expTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc3_err
  generalize hacc3_def : brecLoop (fun k => exp60StepFn w60 (3 + k)) m0 s60 = acc3 at *
  -- Truncation bound on expPartSum (4 + m0) w = expTail w 0 (3 + m0):
  have hrem : |Real.exp (-w) - expTail w 0 (3 + m0)| ≤ 1 / 200 := by
    rw [expTail_zero_left]
    have h1 := abs_exp_neg_sub_expPartSum_le (3 + m0 + 1) hw0
    have h2 := pow_div_factorial_anti hw0 (by linarith) (a := 13) (b := 3 + m0 + 1)
      (by omega) (by omega)
    have h3 : w ^ 13 / (Nat.factorial 13 : ℝ) ≤ (37 / 10) ^ 13 / (Nat.factorial 13 : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hw0 hw 13) (by positivity)
    have h4 : (37 / 10 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ) ≤ 1 / 200 := by norm_num [Nat.factorial]
    exact h1.trans (h2.trans (h3.trans h4))
  have hexp_lb : (1 / 64 : ℝ) ≤ Real.exp (-w) := exp_neg_ge_of_le_37_10 hw
  have ht0_lb : 1 / 100 ≤ expTail w 0 (3 + m0) := by linarith [(abs_le.mp hrem).2]
  have ht0_step := expTail_step w 0 (2 + m0)
  have ht1_step := expTail_step w 1 (1 + m0)
  have ht2_step := expTail_step w 2 m0
  have hc0_inv : (((0 : ℕ) + 1 : ℝ)⁻¹) = 1 := by norm_num
  have hc1_inv : (((1 : ℕ) + 1 : ℝ)⁻¹) = 1 / 2 := by norm_num
  have hc2_inv : (((2 : ℕ) + 1 : ℝ)⁻¹) = 1 / 3 := by norm_num
  rw [hc0_inv, mul_one, show 0 + 1 = 1 by rfl, show 2 + m0 + 1 = 3 + m0 by omega] at ht0_step
  rw [hc1_inv, show 1 + 1 = 2 by rfl, show 1 + m0 + 1 = 2 + m0 by omega] at ht1_step
  rw [hc2_inv, show 2 + 1 = 3 by rfl, show m0 + 1 = 1 + m0 by omega] at ht2_step
  -- Step k = 2:
  have ha3_le1 : (acc3 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc3_le)
  have hk2_cond : ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc3 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha3_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_ub : expTail w 1 (2 + m0) ≤ 99 / 290 := by
        have h1 : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
      have ht2_lb : 13 / 37 ≤ expTail w 2 (1 + m0) := by
        have h1 : 65 / 100 ≤ w * (1 / 2) * expTail w 2 (1 + m0) := by linarith [ht1_step, ht1_ub]
        have hnn : 0 ≤ expTail w 2 (1 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw29, hlt]
        nlinarith only [h1, hw, hnn]
      have ht3_prod : (w * (1 / 3)) * expTail w 3 m0 ≤ 24 / 37 := by linarith [ht2_step, ht2_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht3_prod hacc3_err (by norm_num)
  obtain ⟨hacc2_le, hacc2_step⟩ := nat_fp60_step (num60 := w60) (den := 3) (acc := acc3) (by omega) hk2_cond
  change exp60StepFn w60 2 acc3 ≤ 2 ^ 60 at hacc2_le
  change |(exp60StepFn w60 2 acc3 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc3 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc2_step
  generalize hacc2_def : exp60StepFn w60 2 acc3 = acc2 at *
  have hacc2_err : |(acc2 : ℝ) / 2 ^ 60 - expTail w 2 (1 + m0)| ≤ 20 / 2 ^ 60 := by
    rw [← ht2_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc2_step
    exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
      hacc2_step hacc3_err (by norm_num)
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc2_le)
  have hk1_cond : ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring]
    rcases le_total w (19 / 10) with hw19 | hw19
    · calc (w * (1 / 2)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (19 / 20) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hexp_ub : Real.exp (-w) ≤ 10 / 29 := by
        have h1 : (29 / 10 : ℝ) ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
        have hmul : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
        have hpos := Real.exp_pos (-w)
        nlinarith only [h1, hmul, hpos]
      have ht0_ub : expTail w 0 (3 + m0) ≤ 36 / 100 := by linarith [(abs_le.mp hrem).1]
      have ht1_lb : 64 / 370 ≤ expTail w 1 (2 + m0) := by
        have h1 : 64 / 100 ≤ w * expTail w 1 (2 + m0) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ expTail w 1 (2 + m0) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw19, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (1 / 2)) * expTail w 2 (1 + m0) ≤ 306 / 370 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60) (den := 2) (acc := acc2) (by omega) hk1_cond
  change exp60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(exp60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((2 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : exp60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - expTail w 1 (2 + m0)| ≤ 38 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_ofNat, show (w60 : ℝ) / ((2 : ℝ) * 2 ^ 60) = w * (1 / 2) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 37 / 20) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc1_le)
  have hk0_cond : ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring]
    rcases le_total w (9 / 10) with hw9 | hw9
    · calc w * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (9 / 10) * 1 := mul_le_mul hw9 ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have ht1_prod : w * expTail w 1 (2 + m0) ≤ 99 / 100 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod hw0 (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨_, hacc0_step⟩ := nat_fp60_step (num60 := w60) (den := 1) (acc := acc1) (by omega) hk0_cond
  change |(exp60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - ((w60 : ℝ) / (((1 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h3_unroll : brecLoop (exp60StepFn w60) 3 acc3 = exp60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc2_def, hacc1_def]
  rw [h3_unroll, ← expTail_zero_left w (3 + m0), ← ht0_step]
  generalize exp60StepFn w60 0 acc1 = acc0 at hacc0_step ⊢
  rw [Nat.cast_one, show (w60 : ℝ) / (1 * 2 ^ 60) = w by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step hw0 hw hacc0_step hacc1_err (by norm_num)

theorem erfQ60Loop_approx {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10) :
    erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60 := by
  generalize hs60_def : Nat.shiftLeft 1 60 = s60
  generalize hw_def : ((w60 : ℝ) / 2 ^ 60) = w at hw ⊢
  have hw0 : 0 ≤ w := by rw [← hw_def]; positivity
  obtain ⟨m1, rfl⟩ : ∃ m1, n = 2 + m1 := ⟨n - 2, by omega⟩
  have hm1_ge : 10 ≤ m1 := by omega
  rw [erfQ60Loop_eq_brecLoop, brecLoop_add]
  have hhi : ∀ (j m : ℕ) (acc : ℕ),
      acc ≤ 2 ^ 60 → |(acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) m| ≤ 10 / 2 ^ 60 →
      brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc ≤ 2 ^ 60 ∧
      |((brecLoop (fun k => erfQ60StepFn w60 (2 + k)) j acc : ℕ) : ℝ) / 2 ^ 60 -
        erfTail w 2 (j + m)| ≤ 10 / 2 ^ 60 := by
    intro j
    induction j with
    | zero => intro m acc hacc herr; simpa [brecLoop_zero] using ⟨hacc, herr⟩
    | succ j ih =>
      intro m acc hacc herr
      rw [brecLoop_succ]
      set mk := 2 + j + 1
      let rat := ((2 * mk - 1 : ℕ) : ℝ) / (((2 * mk + 1) * mk : ℕ) : ℝ)
      have hrat_nn : 0 ≤ rat := by positivity
      have hrat_le : rat ≤ 5 / 21 := by
        dsimp only [rat]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact_mod_cast erf_rat_bound_ge3 mk (by omega)
      have hr_eq : ((w60 * (2 * mk - 1) : ℕ) : ℝ) / ((((2 * mk + 1) * mk : ℕ) : ℝ) * 2 ^ 60) =
          w * rat := by
        rw [← hw_def]; dsimp only [rat]
        rw [Nat.cast_mul, div_eq_mul_inv, mul_inv]
        ring
      have hwr_le : w * rat ≤ 37 / 42 := by
        calc w * rat ≤ (37 / 10) * (5 / 21) := mul_le_mul hw hrat_le hrat_nn (by norm_num)
          _ = 37 / 42 := by ring
      have ha_le1 : (acc : ℝ) / 2 ^ 60 ≤ 1 :=
        (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc)
      have ha_nn : 0 ≤ (acc : ℝ) / 2 ^ 60 := by positivity
      obtain ⟨hstep_le, hstep_err⟩ := nat_fp60_step
        (num60 := w60 * (2 * mk - 1)) (den := (2 * mk + 1) * mk) (acc := acc)
        (by positivity) (by
          rw [hr_eq]
          calc (w * rat) * ((acc : ℝ) / 2 ^ 60)
              ≤ (37 / 42) * 1 := mul_le_mul hwr_le ha_le1 ha_nn (by norm_num)
            _ ≤ 1 := by norm_num)
      rw [hr_eq] at hstep_err
      change erfQ60StepFn w60 (2 + j) acc ≤ 2 ^ 60 at hstep_le
      change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * ((acc : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hstep_err
      have herr_next : |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - erfTail w (2 + j) (m + 1)| ≤
          10 / 2 ^ 60 := by
        rw [← erfTail_step]
        change |(erfQ60StepFn w60 (2 + j) acc : ℝ) / 2 ^ 60 - (1 - w * rat * erfTail w (2 + (j + 1)) m)| ≤ 10 / 2 ^ 60
        exact fp_horner_err_step (mul_nonneg hw0 hrat_nn) hwr_le hstep_err herr (by norm_num)
      have hres := ih (m + 1) _ hstep_le herr_next
      rwa [show j + (m + 1) = j + 1 + m by omega] at hres
  have hs60_val : s60 = 2 ^ 60 := by rw [← hs60_def, nat_shl_eq, Nat.one_mul]
  have hs60_eq : (s60 : ℝ) / 2 ^ 60 = 1 := by
    rw [hs60_val, Nat.cast_pow, Nat.cast_ofNat]
    exact div_self (by positivity : (2 : ℝ) ^ 60 ≠ 0)
  obtain ⟨hacc2_le, hacc2_err⟩ := hhi m1 0 s60 (by rw [hs60_val])
    (by rw [hs60_eq, erfTail_zero_right, sub_self, abs_zero]; positivity)
  clear hhi
  rw [Nat.add_zero] at hacc2_err
  generalize hacc2_def : brecLoop (fun k => erfQ60StepFn w60 (2 + k)) m1 s60 = acc2 at *
  generalize hew_def : Real.sqrt w = ew
  have hew0 : 0 ≤ ew := by rw [← hew_def]; exact Real.sqrt_nonneg w
  have hew2 : ew ≤ 2 := by
    rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hew_sq : ew ^ 2 = w := by rw [← hew_def]; exact Real.sq_sqrt hw0
  have hrem : |erfInt_real_aux ew - ew * erfTail w 0 (2 + m1)| ≤ 1 / 40 := by
    rw [← hew_sq, erfTail_zero_left]
    have h1 := abs_erfInt_sub_erfPartSum_le (2 + m1 + 1) hew0 hew2
    have hle2 : ew * (4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ) ≤
        2 * ((4 : ℝ) ^ (2 + m1 + 1) / ((2 + m1 + 1).factorial : ℝ)) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right hew2 (by positivity)
    have h2 := pow_div_factorial_anti (by norm_num) (le_rfl) (a := 13) (b := 2 + m1 + 1)
      (by omega) (by omega)
    have h3 : 2 * ((4 : ℝ) ^ 13 / (Nat.factorial 13 : ℝ)) ≤ 1 / 40 := by norm_num [Nat.factorial]
    exact h1.trans (hle2.trans (by linarith))
  have ht0_step := erfTail_step w 0 (1 + m1)
  have ht1_step := erfTail_step w 1 m1
  dsimp only [] at ht0_step ht1_step
  have hr0 : ((2 * (0 + 1) - 1 : ℕ) : ℝ) / (((2 * (0 + 1) + 1) * (0 + 1) : ℕ) : ℝ) = 1 / 3 := by norm_num
  have hr1 : ((2 * (1 + 1) - 1 : ℕ) : ℝ) / (((2 * (1 + 1) + 1) * (1 + 1) : ℕ) : ℝ) = 3 / 10 := by norm_num
  rw [hr0, show 0 + 1 = 1 by rfl, show 1 + m1 + 1 = 2 + m1 by omega] at ht0_step
  rw [hr1, show 1 + 1 = 2 by rfl, show m1 + 1 = 1 + m1 by omega] at ht1_step
  -- Step k = 1:
  have ha2_le1 : (acc2 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc2_le)
  have hk1_cond : (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring]
    rcases le_total w (32 / 10) with hw32 | hw32
    · calc (w * (3 / 10)) * ((acc2 : ℝ) / 2 ^ 60)
          ≤ (96 / 100) * 1 := mul_le_mul (by linarith) ha2_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 17 / 10 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_ub : erfInt_real_aux ew ≤ 9 / 10 :=
        (erfInt_strictMono.monotone hew2).trans erfInt_two_lt_nine_tenths.le
      have ht0_ub : erfTail w 0 (2 + m1) ≤ 37 / 68 := by
        have h1 : ew * erfTail w 0 (2 + m1) ≤ 37 / 40 := by linarith [(abs_le.mp hrem).1]
        by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
      have ht1_lb : 27 / 74 ≤ erfTail w 1 (1 + m1) := by
        have h1 : 31 / 68 ≤ w * (1 / 3) * erfTail w 1 (1 + m1) := by linarith [ht0_step, ht0_ub]
        have hnn : 0 ≤ erfTail w 1 (1 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hw32, hlt]
        nlinarith only [h1, hw, hnn]
      have ht2_prod : (w * (3 / 10)) * erfTail w 2 m1 ≤ 47 / 74 := by linarith [ht1_step, ht1_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht2_prod hacc2_err (by norm_num)
  obtain ⟨hacc1_le, hacc1_step⟩ := nat_fp60_step (num60 := w60 * 3) (den := 10) (acc := acc2) (by omega) hk1_cond
  change erfQ60StepFn w60 1 acc2 ≤ 2 ^ 60 at hacc1_le
  change |(erfQ60StepFn w60 1 acc2 : ℝ) / 2 ^ 60 - (1 - (((w60 * 3 : ℕ) : ℝ) / (((10 : ℕ) : ℝ) * 2 ^ 60)) * ((acc2 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc1_step
  generalize hacc1_def : erfQ60StepFn w60 1 acc2 = acc1 at *
  have hacc1_err : |(acc1 : ℝ) / 2 ^ 60 - erfTail w 1 (1 + m1)| ≤ 13 / 2 ^ 60 := by
    rw [← ht1_step]
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
      show (w60 : ℝ) * 3 / ((10 : ℝ) * 2 ^ 60) = w * (3 / 10) by rw [← hw_def]; ring] at hacc1_step
    exact fp_horner_err_step (by linarith) (C := 111 / 100) (by linarith)
      hacc1_step hacc2_err (by norm_num)
  -- Step k = 0:
  have ha1_le1 : (acc1 : ℝ) / 2 ^ 60 ≤ 1 :=
    (div_le_one (by positivity)).mpr (by rw [← Nat.cast_ofNat, ← Nat.cast_pow]; exact_mod_cast hacc1_le)
  have hk0_cond : (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60) ≤ 1 := by
    rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring]
    rcases le_total w (29 / 10) with hw29 | hw29
    · calc (w * (1 / 3)) * ((acc1 : ℝ) / 2 ^ 60)
          ≤ (29 / 30) * 1 := mul_le_mul (by linarith) ha1_le1 (by positivity) (by norm_num)
        _ ≤ 1 := by norm_num
    · have hew_ge : 47 / 100 ≤ ew := by
        rw [← hew_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 100)]
        exact Real.sqrt_le_sqrt (by norm_num; linarith)
      have herf_lb : 2 / 5 ≤ erfInt_real_aux ew :=
        (by norm_num : (2 / 5 : ℝ) ≤ 43 / 100).trans
          (erfInt_47_100_bounds.1.le.trans (erfInt_strictMono.monotone hew_ge))
      have ht0_lb : 3 / 16 ≤ erfTail w 0 (2 + m1) := by
        have h1 : 15 / 40 ≤ ew * erfTail w 0 (2 + m1) := by linarith [(abs_le.mp hrem).2]
        have hnn : 0 ≤ erfTail w 0 (2 + m1) := by
          by_contra hlt; rw [not_le] at hlt; nlinarith only [h1, hew_ge, hlt]
        nlinarith only [h1, hew2, hnn]
      have ht1_prod : (w * (1 / 3)) * erfTail w 1 (1 + m1) ≤ 13 / 16 := by linarith [ht0_step, ht0_lb]
      exact fp_cond_of_tail_prod (by linarith) (by linarith) ht1_prod hacc1_err (by norm_num)
  obtain ⟨hacc0_le, hacc0_step⟩ := nat_fp60_step (num60 := w60 * 1) (den := 3) (acc := acc1) (by omega) hk0_cond
  change erfQ60StepFn w60 0 acc1 ≤ 2 ^ 60 at hacc0_le
  change |(erfQ60StepFn w60 0 acc1 : ℝ) / 2 ^ 60 - (1 - (((w60 * 1 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) * 2 ^ 60)) * ((acc1 : ℝ) / 2 ^ 60))| ≤ 1 / 2 ^ 60 at hacc0_step
  have h2_unroll : brecLoop (erfQ60StepFn w60) 2 acc2 = erfQ60StepFn w60 0 acc1 := by
    rw [brecLoop_succ, brecLoop_succ, brecLoop_zero, hacc1_def]
  rw [h2_unroll]
  generalize erfQ60StepFn w60 0 acc1 = acc0 at hacc0_le hacc0_step ⊢
  refine ⟨hacc0_le, ?_⟩
  rw [← ht0_step]
  rw [Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    show (w60 : ℝ) * 1 / ((3 : ℝ) * 2 ^ 60) = w * (1 / 3) by rw [← hw_def]; ring] at hacc0_step
  exact fp_horner_err_step (by linarith) (C := 37 / 30) (by linarith)
    hacc0_step hacc1_err (by norm_num)

end
end YuHalf.Profile.NewtonOk

theorem solution :
    (∀ {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 4)
    {a b : ℕ} (ha : 4 ≤ a) (hab : a ≤ b), w ^ b / (b.factorial : ℝ) ≤ w ^ a / (a.factorial : ℝ)) ∧
    (∀ {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10), |(expNeg60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      expPartSum (n + 1) ((w60 : ℝ) / 2 ^ 60)| ≤ 150 / 2 ^ 60) ∧
    (∀ {w60 n : ℕ} (hn : 12 ≤ n)
    (hw : (w60 : ℝ) / 2 ^ 60 ≤ 37 / 10), erfQ60Loop w60 n (Nat.shiftLeft 1 60) ≤ 2 ^ 60 ∧
    |(erfQ60Loop w60 n (Nat.shiftLeft 1 60) : ℝ) / 2 ^ 60 -
      erfTail ((w60 : ℝ) / 2 ^ 60) 0 n| ≤ 20 / 2 ^ 60) := ⟨@YuHalf.Profile.NewtonOk.pow_div_factorial_anti, @YuHalf.Profile.NewtonOk.expNeg60Loop_approx, @YuHalf.Profile.NewtonOk.erfQ60Loop_approx⟩
