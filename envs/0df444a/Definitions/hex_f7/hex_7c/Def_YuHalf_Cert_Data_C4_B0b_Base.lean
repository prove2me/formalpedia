-- Prove2me | Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
-- name    : YuHalf_Cert_Data_C4_B0b_Base
-- status  : Definition
-- author  : @bhiaibogf
-- created : 2026-12-12T21:58:22.605331+00:00
-- url     : https://prove2.me/theorems/f77cecc8-0621-553b-99b5-ca18a2648680
-- title:
--   Dyadic parameters for Check 4 noise band B0b
-- statement:
--   The exact interval parameters for noise band B0b in the compact Cauchy–Schwarz comparison of Appendix F.6. Each center strip has a fixed affine cap. The small parameter identities connect the precomputed interval inputs used to replay the witness trees with the shared interval checker.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Data/C4_B0b_Base.lean#L16-L134

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Rewrote the imports to resolve against the registered Check 4 modules.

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

import Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

def bandC4_B0b : BandSpec :=
  { name := "B0b"
    dLo  := ⟨1, 100000⟩
    dHi  := ⟨5, 100000⟩
    al   := ⟨808, 1000⟩
    mu   := ⟨8086, 10000⟩
    lam  := ⟨820, 1000⟩ }

abbrev fn4_B0b_s0_0 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s0_1 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s0_2 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s0_3 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s0_4 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
  (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s1_0 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s1_1 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s1_2 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s1_3 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
  (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s2_0 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall

abbrev fn4_B0b_s2_1 := checkC4Leaf (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
  bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.zero) (B.ofRat 3 8)
  (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall

-- Pre-forced Fn4Params
theorem p_fn4_B0b_s0_0 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207668492254918084775220822575, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s0_1 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207670568407480725086407132254, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s0_2 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207674511745379584217461493267, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s0_3 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207681604158333509228482223455, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s0_4 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.two) (B.zero)
      (B.mul (SValPt (B.ofRat 1 32)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423366122741130884119651122413568, 0, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423207694047443497175299308904229, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s1_0 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207715042797338226648965082756, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s1_1 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 8)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207748089807383374865770890855, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s1_2 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207773302715627258526389053495, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s1_3 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.one) (B.ofRat 1 16)
      (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩, ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩, ⟨6277101735386680763835789423207792634130279190198097101917, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s2_0 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.zero) (B.ofRat 3 8)
      (B.mul (SValPt (B.ofRat 5 16)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩, ⟨6277101735386680763835789423207807031405258079558173666285, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel
theorem p_fn4_B0b_s2_1 :
    mkFn4Params (sArb bandC4_B0b.dLo.toB) (sArb bandC4_B0b.dHi.toB)
      bandC4_B0b.al.toB bandC4_B0b.mu.toB bandC4_B0b.lam.toB (B.zero) (B.ofRat 3 8)
      (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall =
    ⟨⟨6277101735386680763835789423286341918714417435985599275714, 5, true⟩, ⟨6277101735386680763835789423207852536122126366805015938434, 121, true⟩, ⟨6277101735386680763835789423208081778439353647600698755770, 55, true⟩, ⟨6277101735386680763835789423271682771413881029239618024767, 1, true⟩, ⟨6277101735386680763835789423222878223305094197281994951361, 1, true⟩, ⟨6277101735386680763835789423337600602625748958117446591447, 3, true⟩, ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩, ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩, ⟨6277101735386680763835789423207817029079510478816132501911, 0, true⟩⟩ := by
  simp (config := { zeta := false }) only [fastSValPt_eq, fastSArb_eq]; decide +kernel

end YuHalf.Cert.Data


