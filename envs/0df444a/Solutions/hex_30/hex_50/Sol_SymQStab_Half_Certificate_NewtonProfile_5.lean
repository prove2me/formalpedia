-- Prove2me | solution 1 for SymQStab.Half.Certificate.NewtonProfile_5
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:53.876939+00:00
-- url     : https://prove2.me/submissions/c356ce44-a8d4-41cf-b9da-656da98b5345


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
import Theorems.hex_ee.hex_95.Thm_SymQStab_Half_Certificate_NewtonProfile_4
import Definitions.hex_c5.hex_ab.Def_YuHalf_Profile_IsoHelpers
import Mathlib.Tactic.IntervalCases
import Definitions.hex_69.hex_8a.Def_YuHalf_Profile_NewtonFormulas

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false
open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers
open YuHalf.Profile.NewtonOk

namespace YuHalf.Profile.NewtonOk

open Classical
open YuHalf.Cert
open YuHalf.Cert.ProfileEval
open YuHalf.Profile.IsoHelpers

noncomputable section

private theorem exactNewton_le : ∀ {eStar x : ℝ} (he0 : 0 ≤ eStar) (hx0 : 0 ≤ x), exactNewton eStar x ≤ eStar := SymQStab.Half.Certificate.NewtonProfile_4.1

private theorem exactNewton_poly_left : ∀ {eStar x W D : ℝ}
    (hx0 : 0 ≤ x) (hxW : x ≤ W) (hxe : x ≤ eStar)
    (hd : eStar - x ≤ D) (hWD : (W / 2) * D + D ^ 2 / 4 ≤ 1), eStar - exactNewton eStar x ≤ polyQPrim (W / 2) D := SymQStab.Half.Certificate.NewtonProfile_4.2.2.2.1

private theorem exactNewton_quad_left : ∀ {eStar x : ℝ}
    (_hx0 : 0 ≤ x) (hxe : x ≤ eStar) (he2 : eStar ≤ 2), eStar - exactNewton eStar x ≤ 2 * (eStar - x) ^ 2 := SymQStab.Half.Certificate.NewtonProfile_4.2.1

private theorem exactNewton_quad_right : ∀ {eStar x : ℝ}
    (he0 : 0 ≤ eStar) (hex : eStar ≤ x) (hx2 : x ≤ 2) (hdiff : x - eStar ≤ 1 / 10), eStar - exactNewton eStar x ≤ 4 * (x - eStar) ^ 2 := SymQStab.Half.Certificate.NewtonProfile_4.2.2.1

private theorem newtonStep60_err : ∀ {t60 x60 n : ℕ} {eStar Wx D U P : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (_hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := SymQStab.Half.Certificate.NewtonProfile_4.2.2.2.2

private theorem newtonStep60_contract_split {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · rcases le_total (eStar - x) D_split with hds | hds
    · have hp := exactNewton_poly_left hx0 hx_hi hxe hds hWD1
      linarith
    · have hx_sub : x ≤ 191 / 100 - D_split := by linarith
      have hp := exactNewton_poly_left hx0 hx_sub hxe (by linarith) hWD2
      linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

private theorem newtonStep60_contract_quad {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D') :
    2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P := by
  obtain ⟨hlo, herr⟩ := newtonStep60_err he_lo he_hi ht_err hn hx_lo hx_hi hWx
    hD_bound hU_bound hD0 hD_hi hU0 hU_hi hP hP_small
  generalize hx'_def : (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 = x' at hlo herr ⊢
  clear hx'_def
  let x := (x60 : ℝ) / 2 ^ 60
  change 2 / 5 ≤ x at hx_lo
  change x ≤ Wx at hx_hi
  change eStar - D ≤ x at hD_bound
  change x ≤ eStar + U at hU_bound
  change |x' - exactNewton eStar x| ≤ P at herr
  have hx0 : 0 ≤ x := by linarith
  have hx2 : x ≤ 2 := by linarith
  have hex_le := exactNewton_le (eStar := eStar) (x := x) (by linarith) hx0
  have h1 := (abs_le.mp herr).1
  have h2 := (abs_le.mp herr).2
  refine ⟨hlo, ?_, by linarith, herr⟩
  rcases le_total x eStar with hxe | hex
  · have hp := exactNewton_quad_left hx0 hxe (by linarith)
    have hsq : (eStar - x) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  · have hq := exactNewton_quad_right (by linarith) hex hx2 (by linarith)
    have hsq : (x - eStar) ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith

end
end YuHalf.Profile.NewtonOk

theorem solution :
    (∀ {t60 x60 n : ℕ} {eStar Wx D U P D_split D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (_hDs_lo : 0 ≤ D_split) (_hDs_hi : D_split ≤ D) (_hDs_191 : D_split ≤ 191 / 100)
    (hWD1 : (Wx / 2) * D_split + D_split ^ 2 / 4 ≤ 1)
    (hWD2 : ((191 / 100 - D_split) / 2) * D + D ^ 2 / 4 ≤ 1)
    (hD'_poly1 : polyQPrim (Wx / 2) D_split + P ≤ D')
    (hD'_poly2 : polyQPrim ((191 / 100 - D_split) / 2) D + P ≤ D')
    (hD'_quad : 4 * U ^ 2 + P ≤ D'), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P) ∧
    (∀ {t60 x60 n : ℕ} {eStar Wx D U P D' : ℝ}
    (he_lo : 47 / 100 ≤ eStar) (he_hi : eStar ≤ 191 / 100)
    (ht_err : |(t60 : ℝ) / 2 ^ 60 - erfInt_real_aux eStar| ≤ 2 / 2 ^ 60)
    (hn : 12 ≤ n)
    (hx_lo : 2 / 5 ≤ (x60 : ℝ) / 2 ^ 60) (hx_hi : (x60 : ℝ) / 2 ^ 60 ≤ Wx)
    (hWx : Wx ≤ 192 / 100)
    (hD_bound : eStar - D ≤ (x60 : ℝ) / 2 ^ 60)
    (hU_bound : (x60 : ℝ) / 2 ^ 60 ≤ eStar + U)
    (hD0 : 0 ≤ D) (hD_hi : D ≤ 104 / 100) (hU0 : 0 ≤ U) (hU_hi : U ≤ 1 / 10)
    (hP : 64 * (2 * (Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 180 / 2 ^ 60 +
            (D + 2 * U) * ((Wx ^ 2) ^ (n + 1) / ((n + 1).factorial : ℝ) + 152 / 2 ^ 60)) +
            2 / 2 ^ 60 ≤ P)
    (hP_small : P ≤ 1 / 50)
    (hD'_left : 2 * D ^ 2 + P ≤ D') (hD'_quad : 4 * U ^ 2 + P ≤ D'), 2 / 5 ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    eStar - D' ≤ (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ∧
    (newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 ≤ eStar + P ∧
    |(newtonStep60 t60 x60 n : ℝ) / 2 ^ 60 - exactNewton eStar ((x60 : ℝ) / 2 ^ 60)| ≤ P) := ⟨@YuHalf.Profile.NewtonOk.newtonStep60_contract_split, @YuHalf.Profile.NewtonOk.newtonStep60_contract_quad⟩
