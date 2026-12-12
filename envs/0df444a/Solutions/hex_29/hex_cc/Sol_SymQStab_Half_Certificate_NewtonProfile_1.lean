-- Prove2me | solution 1 for SymQStab.Half.Certificate.NewtonProfile_1
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:28.446574+00:00
-- url     : https://prove2.me/submissions/d2fbccc0-4125-461d-876d-d5b5bb7793b1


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

theorem exp_neg_ge_of_le_37_10 {u : ℝ} (hu : u ≤ 37 / 10) :
    (1 / 64 : ℝ) ≤ Real.exp (-u) := by
  have h1 : 1 - u / 32 ≤ Real.exp (-u / 32) := by
    linarith [Real.add_one_le_exp (-u / 32)]
  have hbase : (283 / 320 : ℝ) ≤ 1 - u / 32 := by linarith
  have hpow : (283 / 320 : ℝ) ^ 32 ≤ (Real.exp (-u / 32)) ^ 32 :=
    pow_le_pow_left₀ (by norm_num) (hbase.trans h1) 32
  have hexp : (Real.exp (-u / 32)) ^ 32 = Real.exp (-u) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hnum : (1 / 64 : ℝ) ≤ (283 / 320 : ℝ) ^ 32 := by norm_num
  exact hnum.trans (hpow.trans_eq hexp)

theorem exp_le_one_add_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + 2 * v := by
  have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have hpos : 0 < 1 - v := by linarith
  have hmul : 1 ≤ (1 - v) * (1 + 2 * v) := by nlinarith
  have hexp : Real.exp v * Real.exp (-v) = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp v * (1 - v) ≤ (1 + 2 * v) * (1 - v) := by
    calc Real.exp v * (1 - v)
        ≤ Real.exp v * Real.exp (-v) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos v).le
      _ = 1 := hexp
      _ ≤ (1 + 2 * v) * (1 - v) := by linarith
  exact le_of_mul_le_mul_right hle hpos

theorem erfInt_two_lt_nine_tenths : erfInt_real_aux 2 < 9 / 10 := by
  have hlt : B.lt (erfInt32 B.two) (B.ofRat 9 10) = true := by decide +kernel
  exact B.lt_sound hlt (Bmem_erfInt32_aux Bmem_two) (by simpa using Bmem_ofRat 9 10)

theorem erfInt_47_100_bounds :
    43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000 := by
  have h1 : B.lt (B.ofRat 43 100) (erfInt32 (B.ofRat 47 100)) = true := by decide +kernel
  have h2 : B.lt (erfInt32 (B.ofRat 47 100)) (B.ofRat 442 1000) = true := by decide +kernel
  exact ⟨B.lt_sound h1 (by simpa using Bmem_ofRat 43 100)
      (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100)),
    B.lt_sound h2 (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 47 100))
      (by simpa using Bmem_ofRat 442 1000)⟩

theorem erfInt_89_100_gt : (69 / 100 : ℝ) < erfInt_real_aux (89 / 100) := by
  have hlt : B.lt (B.ofRat 69 100) (erfInt32 (B.ofRat 89 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 69 100)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 89 100))

theorem erfInt_191_100_gt : (8794 / 10000 : ℝ) < erfInt_real_aux (191 / 100) := by
  have hlt : B.lt (B.ofRat 8794 10000) (erfInt32 (B.ofRat 191 100)) = true := by decide +kernel
  exact B.lt_sound hlt (by simpa using Bmem_ofRat 8794 10000)
    (Bmem_erfInt32_aux (by simpa using Bmem_ofRat 191 100))

theorem e_ext_collar_bounds {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96) :
    47 / 100 ≤ e_ext c ∧ e_ext c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000 := by
  have hc_lo : 3 / 1024 ≤ c := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hc_hi : c ≤ 1021 / 1024 := by
    have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 1024 := by norm_num
    linarith
  have hspec := (e_ext_spec hc_lo hc_hi).2
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by linarith [Real.pi_lt_d20]
  have hsp_lo : (1772 / 1000 : ℝ) ≤ Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772 / 1000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsp_hi : Real.sqrt Real.pi ≤ (1772454 / 1000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1772454 / 1000000)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have ht_lo : (442 / 1000 : ℝ) ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) := by
    have h1m2c : (1 / 2 - 4 / 2 ^ 96 : ℝ) ≤ 1 - 2 * c := by linarith
    have hnn : (0 : ℝ) ≤ 1 / 2 - 4 / 2 ^ 96 := by norm_num
    have h1 : (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) ≤
        (Real.sqrt Real.pi / 2) * (1 - 2 * c) :=
      mul_le_mul (by linarith) h1m2c hnn (by positivity)
    have hnum : (442 / 1000 : ℝ) ≤ (1772 / 1000 / 2 : ℝ) * (1 / 2 - 4 / 2 ^ 96) := by norm_num
    exact hnum.trans h1
  have ht_hi : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ (8794 / 10000 : ℝ) := by
    have h1m2c : 1 - 2 * c ≤ (127 / 128 + 4 / 2 ^ 96 : ℝ) := by linarith
    have hnn : (0 : ℝ) ≤ 1 - 2 * c := by
      have : (2 : ℝ) / 2 ^ 96 ≤ 1 / 8 := by norm_num
      linarith
    have h1 : (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤
        (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) :=
      mul_le_mul (by linarith) h1m2c hnn (by norm_num)
    have hnum : (1772454 / 1000000 / 2 : ℝ) * (127 / 128 + 4 / 2 ^ 96) ≤ 8794 / 10000 := by
      norm_num
    exact h1.trans hnum
  have herf47 := erfInt_47_100_bounds.2
  have herf191 := erfInt_191_100_gt
  refine ⟨?_, ?_, ht_lo, ht_hi⟩
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)
  · exact erfInt_strictMono.le_iff_le.mp (by linarith)

theorem sub_erfInt_mono {a b : ℝ} (hab : a ≤ b) :
    a - erfInt_real_aux a ≤ b - erfInt_real_aux b := by
  let g : ℝ → ℝ := fun s => s - erfInt_real_aux s
  have hg : ∀ s : ℝ, HasDerivAt g (1 - Real.exp (-(s ^ 2))) s :=
    fun s => (hasDerivAt_id s).sub (erfInt_hasDerivAt s)
  have hle := le_of_hasDerivAt_nonneg_off_finset ∅ hab
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ _ => ⟨_, hg s, by
      have : Real.exp (-(s ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s])
      linarith⟩)
  dsimp only [g] at hle
  exact hle

private theorem nat_shl_eq (x n : ℕ) : Nat.shiftLeft x n = x * 2 ^ n := Nat.shiftLeft_eq x n

private theorem nat_shr_eq (x n : ℕ) : Nat.shiftRight x n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n

private theorem nat_div_eq (x y : ℕ) : Nat.div x y = x / y := rfl

private theorem abs_le_abs_sub_add (m x : ℝ) : |m| ≤ |x - m| + |x| := by
  simpa [abs_sub_comm] using abs_add_le (m - x) x

private theorem abs_one_sub_le (x : ℝ) : |1 - x| ≤ 1 + |x| := by
  calc |1 - x| = |1 + (-x)| := by rw [sub_eq_add_neg]
    _ ≤ |1| + |-x| := abs_add_le 1 (-x)
    _ = 1 + |x| := by rw [abs_one, abs_neg]

private theorem nonneg_of_zero_le {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf) :
    B.nonneg x = true := by
  have hle := le_true_of_ubOf_le_lbOf B.zero_exact.1 hok (by rw [B.zero_exact.2.2]; exact hlb)
  unfold B.le at hle; unfold B.nonneg
  simp only [B.zero, hok, band, Nat.add_eq, Nat.zero_add] at hle ⊢
  exact hle

private theorem cO_eq : (B.cO : ℝ) = 2 ^ 192 := by unfold B.cO; norm_num

private theorem cO2_eq : (B.cO2 : ℝ) = 2 * 2 ^ 192 := by unfold B.cO2; norm_num

private theorem cS_eq : (B.cS : ℝ) = 2 ^ 96 := by unfold B.cS; norm_num

private theorem cC_eq : (B.cC : ℝ) = 2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96 := by
  unfold B.cC; norm_num

private theorem am_eq_abs_mid (a : B) : (B.am a : ℝ) / 2 ^ 96 = |a.mid| := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  unfold B.am B.mid
  simp only [Nat.add_eq, Nat.sub_eq]
  rcases le_total a.M B.cO with h | h
  · have hR : (a.M : ℝ) ≤ 2 ^ 192 := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonpos (by linarith)]
    ring
  · have hR : (2 : ℝ) ^ 192 ≤ a.M := by rw [← cO_eq]; exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, cO_eq,
      abs_div, abs_of_pos hS, abs_of_nonneg (by linarith)]

theorem B_sub_ok_rad {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024) :
    (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hbM : b.M ≤ B.cO2 := by
    have h1 : (b.M : ℝ) - 2 ^ 192 ≤ 1024 * 2 ^ 96 := by
      have := (abs_le.mp hb).2; unfold B.mid at this; exact (div_le_iff₀ hS).mp this
    have h2 : (b.M : ℝ) ≤ (B.cO2 : ℝ) := by
      rw [cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  have haM : B.cO ≤ a.M + (B.cO2 - b.M) := by
    have h1 : -1024 * 2 ^ 96 ≤ ((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192) := by
      have := (abs_le.mp hab).1; unfold B.mid at this
      have hdiv : -1024 ≤ (((a.M : ℝ) - 2 ^ 192) - ((b.M : ℝ) - 2 ^ 192)) / 2 ^ 96 := by linarith
      have := (le_div_iff₀ hS).mp hdiv; linarith
    have h2 : (B.cO : ℝ) ≤ ((a.M + (B.cO2 - b.M) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hbM, cO_eq, cO2_eq]
      have hnum : (1024 : ℝ) * 2 ^ 96 ≤ 2 ^ 192 := by norm_num
      linarith
    exact (Nat.cast_le (α := ℝ)).mp h2
  refine ⟨rfl, ?_⟩
  unfold B.sub B.subR B.addR B.negR B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.sub_eq_zero_of_le hbM, Nat.sub_eq_zero_of_le haM,
    Nat.add_zero, Nat.cast_add]
  ring

private theorem B_rad_nonneg (a : B) : 0 ≤ a.rad := by
  unfold B.rad; positivity

private theorem cO_le_add_of_add_le {cO M R : ℕ} (h : cO + R ≤ M) : cO ≤ M + R := by
  omega

private theorem loNat_le_hiNat (a : B) : B.loNat a ≤ B.hiNat a := by
  unfold B.loNat B.hiNat
  simp only [Nat.sub_eq, Nat.add_eq]
  generalize B.cO = cO_n
  omega

private theorem sub_le_add_nat (x y : ℕ) : Nat.sub x y ≤ Nat.add x y := by
  simp only [Nat.sub_eq, Nat.add_eq]; omega

private theorem natMax_mid_le {lo hi mid : ℕ} (hm : mid = (lo + hi + 1) / 2) :
    B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 := by
  unfold B.natMax
  cases Nat.blt (Nat.sub mid lo) (Nat.sub hi mid) <;>
    (simp only [bsel_true, bsel_false, Nat.sub_eq]; omega)

private theorem mk_ok (m r : ℕ) (k : Bool) : (B.mk m r k).ok = k := rfl

private theorem mk_rad_zero (m : ℕ) (k : Bool) : (B.mk m 0 k).rad = 0 := by
  change ((0 : ℕ) : ℝ) / 2 ^ 96 = 0
  rw [Nat.cast_zero, zero_div]

private theorem fromNonnegBounds_eq (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private theorem fromNonnegBounds_ok (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private theorem bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private theorem mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private theorem mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem sqR_eq (a : B) (k : Bool) :
    B.sqR a k =
      bsel (Nat.beq (Nat.add (B.am a) a.R) 0)
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (Nat.sub (B.am a) a.R) (Nat.sub (B.am a) a.R)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (Nat.add (B.am a) a.R) (Nat.add (B.am a) a.R)) 96) 1)
          k) := rfl

private theorem sqR_ok (a : B) (k : Bool) : (B.sqR a k).ok = k :=
  (congrArg B.ok (sqR_eq a k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private theorem mul_eq_bsel (a b : B) :
    B.mul a b = bsel (band (B.isNonnegRaw a) (B.isNonnegRaw b))
      (B.mulNonnegR a b (band a.ok b.ok)) (B.mulR a b (band a.ok b.ok)) := rfl

theorem B_mul_ok (a b : B) : (B.mul a b).ok = band a.ok b.ok :=
  (congrArg B.ok (mul_eq_bsel a b)).trans
    (bsel_ok_same _ _ _ (band a.ok b.ok) (mulNonnegR_ok a b _) rfl)

theorem B_div_ok (a b : B) : (B.div a b).ok = band a.ok (band b.ok (B.invV b)) :=
  B_mul_ok a (B.inv b)

private theorem shr_bounds_nat (x n : ℕ) :
    ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n := by
  rw [nat_shr_eq]
  have h1 : (x / 2 ^ n) * 2 ^ n ≤ x := Nat.div_mul_le_self x (2 ^ n)
  have h2 : x ≤ (x / 2 ^ n) * 2 ^ n + 2 ^ n :=
    (Nat.lt_div_mul_add (a := x) (b := 2 ^ n) (pow_pos (by decide : 0 < 2) n)).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

private theorem div_bounds_nat (x d : ℕ) (hd : 0 < d) :
    ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d := by
  have h1 : (x / d) * d ≤ x := Nat.div_mul_le_self x d
  have h2 : x ≤ (x / d) * d + d := (Nat.lt_div_mul_add (a := x) (b := d) hd).le
  constructor
  · have hc := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at hc; exact hc
  · have hc := (Nat.cast_le (α := ℝ)).mpr h2
    push_cast at hc; linarith

theorem B_mul_ok_rad {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512) :
    (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hb_rad_nn : 0 ≤ b.rad := B_rad_nonneg b
  refine ⟨B_mul_ok a b, ?_⟩
  unfold B.mul
  cases hnn : band (B.isNonnegRaw a) (B.isNonnegRaw b)
  · rw [bsel_false]
    unfold B.mulR B.rad
    have hno_uf : Nat.shiftLeft (Nat.add a.M b.M) 192 ≤ Nat.add (Nat.mul a.M b.M) B.cC := by
      simp only [Nat.add_eq, Nat.mul_eq]
      have ha_abs : |(a.M : ℝ) - 2 ^ 192| ≤ 8 * 2 ^ 96 := by
        have h1 : |a.mid| ≤ 8 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hb_abs' : |(b.M : ℝ) - 2 ^ 192| ≤ 512 * 2 ^ 96 := by
        have h1 : |b.mid| ≤ 512 := by linarith
        unfold B.mid at h1; rw [abs_div, abs_of_pos hS, div_le_iff₀ hS] at h1; exact h1
      have hprod : -4096 * (2 ^ 96 : ℝ) ^ 2 ≤ ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) := by
        have hle : |((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192)| ≤ 4096 * (2 ^ 96 : ℝ) ^ 2 := by
          rw [abs_mul]
          calc |(a.M : ℝ) - 2 ^ 192| * |(b.M : ℝ) - 2 ^ 192|
              ≤ (8 * 2 ^ 96) * (512 * 2 ^ 96) :=
                mul_le_mul ha_abs hb_abs' (abs_nonneg _) (by positivity)
            _ = 4096 * (2 ^ 96) ^ 2 := by ring
        linarith [(abs_le.mp hle).1]
      have hreal : ((Nat.shiftLeft (a.M + b.M) 192 : ℕ) : ℝ) ≤ ((a.M * b.M + B.cC : ℕ) : ℝ) := by
        rw [nat_shl_eq]
        push_cast
        rw [cC_eq]
        have hid : (a.M : ℝ) * b.M + (2 ^ 192 * 2 ^ 192 + 2 ^ 192 * 2 ^ 96) -
            ((a.M : ℝ) + b.M) * 2 ^ 192 =
            ((a.M : ℝ) - 2 ^ 192) * ((b.M : ℝ) - 2 ^ 192) + 2 ^ 192 * 2 ^ 96 := by ring
        have hbig : (4096 : ℝ) * (2 ^ 96) ^ 2 ≤ 2 ^ 192 * 2 ^ 96 := by norm_num
        linarith
      exact (Nat.cast_le (α := ℝ)).mp hreal
    have hsub0 : Nat.sub (Nat.shiftLeft (Nat.add a.M b.M) 192) (Nat.add (Nat.mul a.M b.M) B.cC) = 0 :=
      Nat.sub_eq_zero_of_le hno_uf
    have hshr0 : Nat.shiftRight 0 96 = 0 := by rw [nat_shr_eq, Nat.zero_div]
    dsimp only []
    rw [hsub0, hshr0]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.add_zero]
    have hdiv : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) ≤
        ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) / 2 ^ 96 := by
      rw [le_div_iff₀ hS]
      exact (shr_bounds_nat _ 96).1
    have ham_a : (B.am a : ℝ) / 2 ^ 96 ≤ A := by rw [am_eq_abs_mid]; linarith
    have ham_b : ((B.am b : ℝ) + b.R) / 2 ^ 96 ≤ K := by
      have : ((B.am b : ℝ) + b.R) / 2 ^ 96 = |b.mid| + b.rad := by
        rw [add_div, am_eq_abs_mid]; rfl
      linarith
    have hdiv' : ((Nat.shiftRight (B.am a * b.R + (B.am b + b.R) * a.R) 96 : ℕ) : ℝ) / 2 ^ 96 ≤
        ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 := by
      have hcast : ((B.am a * b.R + (B.am b + b.R) * a.R : ℕ) : ℝ) =
          (B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R := by push_cast; ring
      rw [← hcast]
      exact div_le_div_of_nonneg_right hdiv hS.le
    have hnum : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 ≤
        A * ((b.R : ℝ) / 2 ^ 96) + K * ((a.R : ℝ) / 2 ^ 96) := by
      have heq : ((B.am a : ℝ) * b.R + ((B.am b : ℝ) + b.R) * a.R) / 2 ^ 96 / 2 ^ 96 =
          ((B.am a : ℝ) / 2 ^ 96) * ((b.R : ℝ) / 2 ^ 96) +
          (((B.am b : ℝ) + b.R) / 2 ^ 96) * ((a.R : ℝ) / 2 ^ 96) := by ring
      rw [heq]
      exact add_le_add (mul_le_mul_of_nonneg_right ham_a hb_rad_nn)
        (mul_le_mul_of_nonneg_right ham_b ha_rad_nn)
    have h34 : (3 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 := by norm_num
    rw [Nat.cast_add, Nat.cast_ofNat, add_div]
    linarith
  · rw [bsel_true]
    obtain ⟨hnna, hnnb⟩ := band_eq_true_iff.mp hnn
    have ha_ge : B.cO + a.R ≤ a.M := by
      unfold B.isNonnegRaw at hnna
      cases hblt : Nat.blt a.M (Nat.add B.cO a.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt a.M (B.cO + a.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      · rw [hblt] at hnna; cases hnna
    have hb_ge : B.cO + b.R ≤ b.M := by
      unfold B.isNonnegRaw at hnnb
      cases hblt : Nat.blt b.M (Nat.add B.cO b.R)
      · exact Nat.le_of_not_lt (fun h => by
          change Nat.blt b.M (B.cO + b.R) = false at hblt; rw [Nat.blt_eq.mpr h] at hblt; cases hblt)
      · rw [hblt] at hnnb; cases hnnb
    unfold B.mulNonnegR; dsimp only []
    cases hzero : bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0)
    · rw [bsel_false]
      unfold B.fromNonnegBounds B.rad; dsimp only []
      generalize hlo_def : Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96 = lo
      generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1 = hi
      generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
      have hlo_le_hi : lo ≤ hi := by
        rw [← hlo_def, ← hhi_def]
        simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
        exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul (loNat_le_hiNat a) (loNat_le_hiNat b))) (Nat.le_succ _)
      have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
        natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
      clear hmid_def
      have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
          ((hi : ℝ) - lo + 1) / 2 := by
        have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans (Nat.div_mul_le_self _ 2))
        push_cast at hc
        rw [Nat.cast_sub hlo_le_hi] at hc
        linarith
      have hlo_lb : ((B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 - 1 ≤ lo := by
        rw [← hlo_def]; simp only [Nat.mul_eq]
        have hs := (shr_bounds_nat (Nat.mul (B.loNat a) (B.loNat b)) 96).2
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        rw [div_sub_one hS.ne', div_le_iff₀ hS]
        linarith
      have hhi_ub : (hi : ℝ) ≤ ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 + 1 := by
        rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
        have hs := (shr_bounds_nat (Nat.mul (B.hiNat a) (B.hiNat b)) 96).1
        simp only [Nat.mul_eq, Nat.cast_mul] at hs
        have h1 : ((Nat.shiftRight (B.hiNat a * B.hiNat b) 96 : ℕ) : ℝ) ≤
            ((B.hiNat a : ℝ) * B.hiNat b) / 2 ^ 96 := (le_div_iff₀ hS).mpr hs
        linarith
      clear hlo_def hhi_def
      have hdiff_ab : (B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b =
          2 * a.R * B.hiNat b + 2 * b.R * B.loNat a := by
        have hla : (B.loNat a : ℝ) = (a.M : ℝ) - B.cO - a.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub ha_ge]; push_cast; ring
        have hha : (B.hiNat a : ℝ) = (a.M : ℝ) - B.cO + a.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le ha_ge)]; push_cast; ring
        have hlb : (B.loNat b : ℝ) = (b.M : ℝ) - B.cO - b.R := by
          unfold B.loNat; simp only [Nat.sub_eq, Nat.add_eq]; rw [Nat.cast_sub hb_ge]; push_cast; ring
        have hhb : (B.hiNat b : ℝ) = (b.M : ℝ) - B.cO + b.R := by
          unfold B.hiNat; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge)]; push_cast; ring
        rw [hla, hha, hlb, hhb]; ring
      have hloA_le : (B.loNat a : ℝ) / 2 ^ 96 ≤ A := by
        have hla : (B.loNat a : ℝ) / 2 ^ 96 = a.mid - a.rad := by
          unfold B.loNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub ha_ge, Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self a.mid]
      have hhiB_le : (B.hiNat b : ℝ) / 2 ^ 96 ≤ K := by
        have hhb : (B.hiNat b : ℝ) / 2 ^ 96 = b.mid + b.rad := by
          unfold B.hiNat B.mid B.rad; simp only [Nat.sub_eq, Nat.add_eq]
          rw [Nat.cast_sub (cO_le_add_of_add_le hb_ge), Nat.cast_add, cO_eq]; ring
        linarith [le_abs_self b.mid]
      have hmid_step : ((hi : ℝ) - lo + 1) / 2 ≤ K * a.R + A * b.R + 3 / 2 := by
        have h1 : (hi : ℝ) - lo ≤ ((B.hiNat a : ℝ) * B.hiNat b - (B.loNat a : ℝ) * B.loNat b) / 2 ^ 96 + 2 := by
          linarith [hlo_lb, hhi_ub]
        rw [hdiff_ab] at h1
        have h2 : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 ≤
            2 * K * a.R + 2 * A * b.R := by
          have heq : (2 * (a.R : ℝ) * B.hiNat b + 2 * b.R * B.loNat a) / 2 ^ 96 =
              2 * a.R * ((B.hiNat b : ℝ) / 2 ^ 96) + 2 * b.R * ((B.loNat a : ℝ) / 2 ^ 96) := by ring
          rw [heq]; nlinarith only [hhiB_le, hloA_le, Nat.cast_nonneg (α := ℝ) a.R, Nat.cast_nonneg (α := ℝ) b.R]
        linarith
      have hfin := div_le_div_of_nonneg_right (hrad_real.trans hmid_step) hS.le
      have heq_rhs : (K * (a.R : ℝ) + A * b.R + 3 / 2) / 2 ^ 96 =
          A * b.rad + K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
      rw [heq_rhs] at hfin
      linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 4 / 2 ^ 96 by norm_num]
    · rw [bsel_true, mk_rad_zero]
      have hA0 : 0 ≤ A := le_trans (by positivity) hA
      have hK0 : 0 ≤ K := le_trans (by positivity) hK
      positivity

theorem B_sq_ok_rad {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K) :
    (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have ha_rad_nn : 0 ≤ a.rad := B_rad_nonneg a
  have hK0 : 0 ≤ K := le_trans (by positivity) hK
  refine ⟨sqR_ok a a.ok, ?_⟩
  unfold B.sq B.sqR; dsimp only []
  generalize hloAbs_def : Nat.sub (B.am a) a.R = loAbs
  generalize hhiAbs_def : Nat.add (B.am a) a.R = hiAbs
  cases Nat.beq hiAbs 0
  · rw [bsel_false]; unfold B.fromNonnegBounds B.rad; dsimp only []
    generalize hlo_def : Nat.shiftRight (Nat.mul loAbs loAbs) 96 = lo
    generalize hhi_def : Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 96) 1 = hi
    generalize hmid_def : Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1 = mid
    have hlo_le_hi : lo ≤ hi := by
      have h1 : loAbs ≤ hiAbs := by rw [← hloAbs_def, ← hhiAbs_def]; exact sub_le_add_nat _ _
      rw [← hlo_def, ← hhi_def]; simp only [nat_shr_eq, Nat.mul_eq, Nat.add_eq]
      exact le_trans (Nat.div_le_div_right (Nat.mul_le_mul h1 h1)) (Nat.le_succ _)
    have hrad_nat : B.natMax (Nat.sub mid lo) (Nat.sub hi mid) ≤ (hi - lo + 1) / 2 :=
      natMax_mid_le (by rw [← hmid_def, nat_shr_eq]; simp only [Nat.add_eq, pow_one])
    clear hmid_def
    have hrad_real : ((B.natMax (Nat.sub mid lo) (Nat.sub hi mid) : ℕ) : ℝ) ≤
        ((hi : ℝ) - lo + 1) / 2 := by
      have hc := (Nat.cast_le (α := ℝ)).mpr ((Nat.mul_le_mul_right 2 hrad_nat).trans (Nat.div_mul_le_self _ 2))
      push_cast at hc
      rw [Nat.cast_sub hlo_le_hi] at hc
      linarith
    have hlo_lb : ((loAbs : ℝ) * loAbs) / 2 ^ 96 - 1 ≤ lo := by
      rw [← hlo_def]; simp only [Nat.mul_eq]
      have hs := (shr_bounds_nat (Nat.mul loAbs loAbs) 96).2
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      rw [div_sub_one hS.ne', div_le_iff₀ hS]
      linarith
    have hhi_ub : (hi : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 + 1 := by
      rw [← hhi_def]; simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_one]
      have hs := (shr_bounds_nat (Nat.mul hiAbs hiAbs) 96).1
      simp only [Nat.mul_eq, Nat.cast_mul] at hs
      have h1 : ((Nat.shiftRight (hiAbs * hiAbs) 96 : ℕ) : ℝ) ≤ ((hiAbs : ℝ) * hiAbs) / 2 ^ 96 :=
        (le_div_iff₀ hS).mpr hs
      linarith
    clear hlo_def hhi_def
    have hsq_diff : (hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs ≤ 4 * a.R * hiAbs := by
      rcases le_total (B.am a) a.R with hle | hle
      · have h0 : loAbs = 0 := by rw [← hloAbs_def]; exact Nat.sub_eq_zero_of_le hle
        have hhi_le : (hiAbs : ℝ) ≤ 2 * a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
          have : (B.am a : ℝ) ≤ a.R := (Nat.cast_le (α := ℝ)).mpr hle
          linarith
        rw [h0, Nat.cast_zero, zero_mul, sub_zero]; nlinarith only [hhi_le, Nat.cast_nonneg (α := ℝ) hiAbs]
      · have hlo_cast : (loAbs : ℝ) = (B.am a : ℝ) - a.R := by
          rw [← hloAbs_def]; simp only [Nat.sub_eq, Nat.cast_sub hle]
        have hhi_cast : (hiAbs : ℝ) = (B.am a : ℝ) + a.R := by
          rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add]
        rw [hlo_cast, hhi_cast]; nlinarith only [Nat.cast_nonneg (α := ℝ) a.R]
    have hhi_K : (hiAbs : ℝ) / 2 ^ 96 ≤ K := by
      have : (hiAbs : ℝ) / 2 ^ 96 = |a.mid| + a.rad := by
        rw [← hhiAbs_def]; simp only [Nat.add_eq, Nat.cast_add, add_div, am_eq_abs_mid]; rfl
      linarith
    clear hloAbs_def hhiAbs_def
    have hstep : ((hi : ℝ) - lo + 1) / 2 ≤ 2 * K * a.R + 3 / 2 := by
      have h1 : (hi : ℝ) - lo ≤ ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 + 2 := by linarith
      have h2 : ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96 ≤ 4 * K * a.R := by
        calc ((hiAbs : ℝ) * hiAbs - (loAbs : ℝ) * loAbs) / 2 ^ 96
            ≤ (4 * (a.R : ℝ) * hiAbs) / 2 ^ 96 := div_le_div_of_nonneg_right hsq_diff hS.le
          _ = 4 * a.R * ((hiAbs : ℝ) / 2 ^ 96) := by ring
          _ ≤ 4 * K * a.R := by nlinarith only [hhi_K, Nat.cast_nonneg (α := ℝ) a.R]
      linarith
    have hfin := div_le_div_of_nonneg_right (hrad_real.trans hstep) hS.le
    have heq_rhs : (2 * K * (a.R : ℝ) + 3 / 2) / 2 ^ 96 =
        2 * K * a.rad + (3 / 2) / 2 ^ 96 := by unfold B.rad; ring
    rw [heq_rhs] at hfin
    linarith [show (3 / 2 : ℝ) / 2 ^ 96 ≤ 2 / 2 ^ 96 by norm_num]
  · rw [bsel_true, mk_rad_zero]
    positivity

theorem B_hull_rad_zero_ok_rad {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M) :
    (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96 := by
  have hS : (0 : ℝ) < 2 ^ 96 := by positivity
  have hmin : B.natMin (Nat.add a.M b.R) (Nat.add b.M a.R) = a.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMin
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hmax : B.natMax (Nat.add a.M a.R) (Nat.add b.M b.R) = b.M := by
    rw [haR, hbR]; simp only [Nat.add_eq, Nat.add_zero]
    unfold B.natMax
    cases hb : Nat.blt a.M b.M
    · rw [bsel_false]
      have : b.M ≤ a.M := Nat.le_of_not_lt (fun h => by rw [Nat.blt_eq.mpr h] at hb; cases hb)
      omega
    · rfl
  have hsh : Nat.add a.R b.R = 0 := by rw [haR, hbR]
  refine ⟨rfl, ?_⟩
  unfold B.hull B.hullR
  rw [hmin, hmax, hsh]
  unfold B.fromShifted B.lbOf B.ubOf B.mid B.rad
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_zero, Nat.sub_zero, Nat.zero_sub,
    Nat.sub_eq_zero_of_le hle, nat_shr_eq, pow_one]
  have hm1 := Nat.div_mul_le_self (a.M + b.M) 2
  have hm2 := Nat.lt_div_mul_add (a := a.M + b.M) (b := 2) (by omega)
  have hr1 := Nat.div_mul_le_self (b.M - a.M) 2
  have hr2 := Nat.lt_div_mul_add (a := b.M - a.M) (b := 2) (by omega)
  set mQ := (a.M + b.M) / 2
  set rQ := (b.M - a.M) / 2
  have hm1R : (mQ : ℝ) * 2 ≤ (a.M : ℝ) + b.M := by exact_mod_cast hm1
  have hm2R : (a.M : ℝ) + b.M ≤ (mQ : ℝ) * 2 + 1 := by
    have : (a.M + b.M : ℕ) ≤ mQ * 2 + 1 := by omega
    exact_mod_cast this
  have hr1R : (rQ : ℝ) * 2 ≤ (b.M : ℝ) - a.M := by
    rw [← Nat.cast_sub hle]; exact_mod_cast hr1
  have hr2R : (b.M : ℝ) - a.M ≤ (rQ : ℝ) * 2 + 1 := by
    have : b.M - a.M ≤ rQ * 2 + 1 := by omega
    rw [← Nat.cast_sub hle]; exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have : ((rQ : ℝ) + 2) / 2 ^ 96 ≤ (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 :=
      div_le_div_of_nonneg_right (by linarith) hS.le
    linarith [show (((b.M : ℝ) - a.M) / 2 + 2) / 2 ^ 96 =
      (((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 - ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96) / 2 + 2 / 2 ^ 96 by ring,
      show (2 : ℝ) / 2 ^ 96 ≤ 3 / 2 ^ 96 by norm_num]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : (a.M : ℝ) - 2 ^ 192 - 3 ≤ ((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2) := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((a.M : ℝ) - 2 ^ 192 - 3) / 2 ^ 96 =
      ((a.M : ℝ) - 2 ^ 192) / 2 ^ 96 - 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) - ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 - ((rQ : ℝ) + 2) / 2 ^ 96 by ring]
  · rw [Nat.cast_add, Nat.cast_ofNat]
    have hnum : ((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2) ≤ (b.M : ℝ) - 2 ^ 192 + 3 := by linarith
    have := div_le_div_of_nonneg_right hnum hS.le
    linarith [show ((b.M : ℝ) - 2 ^ 192 + 3) / 2 ^ 96 =
      ((b.M : ℝ) - 2 ^ 192) / 2 ^ 96 + 3 / 2 ^ 96 by ring,
      show (((mQ : ℝ) - 2 ^ 192) + ((rQ : ℝ) + 2)) / 2 ^ 96 =
        ((mQ : ℝ) - 2 ^ 192) / 2 ^ 96 + ((rQ : ℝ) + 2) / 2 ^ 96 by ring]

end
end YuHalf.Profile.NewtonOk

theorem solution :
    (∀ {u : ℝ} (hu : u ≤ 37 / 10), (1 / 64 : ℝ) ≤ Real.exp (-u)) ∧
    (∀ {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2), Real.exp v ≤ 1 + 2 * v) ∧
    (erfInt_real_aux 2 < 9 / 10) ∧
    (43 / 100 < erfInt_real_aux (47 / 100) ∧ erfInt_real_aux (47 / 100) < 442 / 1000) ∧
    ((69 / 100 : ℝ) < erfInt_real_aux (89 / 100)) ∧
    ((8794 / 10000 : ℝ) < erfInt_real_aux (191 / 100)) ∧
    (∀ {c : ℝ}
    (hc0 : 1 / 256 - 2 / 2 ^ 96 ≤ c) (hc1 : c ≤ 1 / 4 + 2 / 2 ^ 96), 47 / 100 ≤ e_ext c ∧ e_ext c ≤ 191 / 100 ∧
    442 / 1000 ≤ (Real.sqrt Real.pi / 2) * (1 - 2 * c) ∧
    (Real.sqrt Real.pi / 2) * (1 - 2 * c) ≤ 8794 / 10000) ∧
    (∀ {a b : ℝ} (hab : a ≤ b), a - erfInt_real_aux a ≤ b - erfInt_real_aux b) ∧
    (∀ (x n : ℕ), Nat.shiftLeft x n = x * 2 ^ n) ∧
    (∀ (x n : ℕ), Nat.shiftRight x n = x / 2 ^ n) ∧
    (∀ (x y : ℕ), Nat.div x y = x / y) ∧
    (∀ (m x : ℝ), |m| ≤ |x - m| + |x|) ∧
    (∀ (x : ℝ), |1 - x| ≤ 1 + |x|) ∧
    (∀ {x : B} (hok : x.ok = true) (hlb : 0 ≤ x.lbOf), B.nonneg x = true) ∧
    ((B.cO : ℝ) = 2 ^ 192) ∧
    ((B.cS : ℝ) = 2 ^ 96) ∧
    (∀ (a : B), (B.am a : ℝ) / 2 ^ 96 = |a.mid|) ∧
    (∀ {a b : B}
    (hb : |b.mid| ≤ 1024) (hab : |a.mid - b.mid| ≤ 1024), (B.sub a b).ok = band a.ok b.ok ∧ (B.sub a b).rad = a.rad + b.rad) ∧
    (∀ (a : B), 0 ≤ a.rad) ∧
    (∀ (a b : B), (B.div a b).ok = band a.ok (band b.ok (B.invV b))) ∧
    (∀ (x n : ℕ), ((Nat.shiftRight x n : ℕ) : ℝ) * 2 ^ n ≤ x ∧
    (x : ℝ) ≤ ((Nat.shiftRight x n : ℕ) + 1) * 2 ^ n) ∧
    (∀ (x d : ℕ) (hd : 0 < d), ((x / d : ℕ) : ℝ) * d ≤ x ∧ (x : ℝ) ≤ ((x / d : ℕ) + 1) * d) ∧
    (∀ {a b : B} {A K : ℝ}
    (hA : |a.mid| + a.rad ≤ A) (hK : |b.mid| + b.rad ≤ K)
    (hA8 : A ≤ 8) (hK512 : K ≤ 512), (B.mul a b).ok = band a.ok b.ok ∧
    (B.mul a b).rad ≤ A * b.rad + K * a.rad + 4 / 2 ^ 96) ∧
    (∀ {a : B} {K : ℝ} (hK : |a.mid| + a.rad ≤ K), (B.sq a).ok = a.ok ∧ (B.sq a).rad ≤ 2 * K * a.rad + 2 / 2 ^ 96) ∧
    (∀ {a b : B}
    (haR : a.R = 0) (hbR : b.R = 0) (hle : a.M ≤ b.M), (B.hull a b).ok = band a.ok b.ok ∧
    (B.hull a b).rad ≤ (b.mid - a.mid) / 2 + 3 / 2 ^ 96 ∧
    a.mid - 3 / 2 ^ 96 ≤ (B.hull a b).lbOf ∧
    (B.hull a b).ubOf ≤ b.mid + 3 / 2 ^ 96) := ⟨@YuHalf.Profile.NewtonOk.exp_neg_ge_of_le_37_10, @YuHalf.Profile.NewtonOk.exp_le_one_add_two_mul, @YuHalf.Profile.NewtonOk.erfInt_two_lt_nine_tenths, @YuHalf.Profile.NewtonOk.erfInt_47_100_bounds, @YuHalf.Profile.NewtonOk.erfInt_89_100_gt, @YuHalf.Profile.NewtonOk.erfInt_191_100_gt, @YuHalf.Profile.NewtonOk.e_ext_collar_bounds, @YuHalf.Profile.NewtonOk.sub_erfInt_mono, @YuHalf.Profile.NewtonOk.nat_shl_eq, @YuHalf.Profile.NewtonOk.nat_shr_eq, @YuHalf.Profile.NewtonOk.nat_div_eq, @YuHalf.Profile.NewtonOk.abs_le_abs_sub_add, @YuHalf.Profile.NewtonOk.abs_one_sub_le, @YuHalf.Profile.NewtonOk.nonneg_of_zero_le, @YuHalf.Profile.NewtonOk.cO_eq, @YuHalf.Profile.NewtonOk.cS_eq, @YuHalf.Profile.NewtonOk.am_eq_abs_mid, @YuHalf.Profile.NewtonOk.B_sub_ok_rad, @YuHalf.Profile.NewtonOk.B_rad_nonneg, @YuHalf.Profile.NewtonOk.B_div_ok, @YuHalf.Profile.NewtonOk.shr_bounds_nat, @YuHalf.Profile.NewtonOk.div_bounds_nat, @YuHalf.Profile.NewtonOk.B_mul_ok_rad, @YuHalf.Profile.NewtonOk.B_sq_ok_rad, @YuHalf.Profile.NewtonOk.B_hull_rad_zero_ok_rad⟩
