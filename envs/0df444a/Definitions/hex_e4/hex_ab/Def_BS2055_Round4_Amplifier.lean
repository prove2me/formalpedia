-- Prove2me | Definitions.hex_e4.hex_ab.Def_BS2055_Round4_Amplifier
-- name    : BS2055_Round4_Amplifier
-- status  : Definition
-- author  : @Leo Shaposhnik
-- created : 2026-10-17T13:42:58.367717+00:00
-- url     : https://prove2.me/theorems/e4ab342b-2a5e-4b55-a1f9-64741ef961f2
-- title:
--   The repeatable eight-layer threshold-tournament amplifier
-- statement:
--   Fix $H=12000000$, $K=2H+1$, $C=2647$, $L=52468059740658586190783040462$ and $B=K^8$. Choose a labeling of the cyclic K-vertex tournament with three labels forbidding coherent sets of size 34, using the proved finite counting inequality. Extend a triple by duplicating its last predicate, apply the recursive tournament construction, and repeat this step. Pair-budget arrays start at the threshold reset arrays and evolve by
--
--   $$
--   Z'_{ij}=33Z_{22}+\max\{Y_{2-j,2-i}+Y_{2-j,2},3Y_{2-j,2}\},\qquad Y'_{ij}=HZ_{2-j,2-i}+3Y_{22}.
--   $$
--
--   The scalar amplifier keeps the middle predicate after eight layers. Recursive coordinate types and finite enumerations are supplied. Common block witnesses lift through one layer with count multiplied by K, through eight layers by B, and through m complete amplifications from the identity bit with count $B^m$. This bundle defines the construction and its explicit block-witness objects; separate theorem nodes prove the sensitivity bounds.
-- source:
--   lean/round2-sharp/Round4/Amplifier.lean; Robin Kothari, accepted proof of SensitivityCampaign.reach_205: https://prove2.me/theorems/4807ab9c-ddde-49d8-83cf-3532a7f795c3 . Upstream OpenAI/math commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a, Apache-2.0: https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Combinatorics/Sensitivity . Verified local source commit 68fbb3b7d855f90678ac519b7ae7f59d160b3aa4: lean/round2-sharp/Round4/Result.lean, achieves_2055, lines 77-94; Arithmetic.lean, certificate_scale/certificate_slack/seed_power_gap; PairTransfer.lean, recursive_pair_zero.

/-
GENERATED FILE — MODIFIED SOURCE NOTICE
Local proof source: block-sensitivity continuation commit 032868f.
Upstream helper source: OpenAI/math commit
1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Credit: Robin Kothari, accepted Prove2Me2.05 amplifier, theorem
4807ab9c-ddde-49d8-83cf-3532a7f795c3; construction adapted with
the local sharp gate refinement and complete verification.
Original modules used in this file:
  lean/round2-sharp/Round4/Amplifier.lean
Modifications: mechanical skeleton subtraction, import rewriting,
and a root solution alias with the same elaborated theorem type.
Copied upstream files previously received only the documented Lean
conditional-proof lemma-name port; mathematical definitions and
statements were preserved. This generated file is local staging.

Upstream Apache2 license (full text):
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

import Mathlib
import Definitions.hex_d2.hex_3a.Def_BS20205_Round2_Bounds
import Definitions.hex_ba.hex_ea.Def_BS20205_Round2_GeneralSeed
import Definitions.hex_81.hex_a0.Def_BS20205_Sharp_Arithmetic
import Definitions.hex_f7.hex_ee.Def_BS20205_Sharp_Bounds
import Definitions.hex_ff.hex_a6.Def_OAI_Combinatorics_Sensitivity_Basic
import Definitions.hex_3b.hex_85.Def_OAI_Combinatorics_Sensitivity_Composition
import Definitions.hex_61.hex_f2.Def_OAI_Combinatorics_Sensitivity_Construction
import Definitions.hex_fa.hex_25.Def_OAI_Combinatorics_Sensitivity_FixedCoordinates
import Definitions.hex_a3.hex_09.Def_OAI_Combinatorics_Sensitivity_HammingBase
import Definitions.hex_d1.hex_db.Def_OAI_Combinatorics_Sensitivity_InitialPredicates
import Definitions.hex_5c.hex_d4.Def_OAI_Combinatorics_Sensitivity_Iterates
import Definitions.hex_03.hex_85.Def_OAI_Combinatorics_Sensitivity_LabelingEvents
import Definitions.hex_15.hex_27.Def_OAI_Combinatorics_Sensitivity_Or
import Definitions.hex_c7.hex_b8.Def_OAI_Combinatorics_Sensitivity_ProfileArithmetic
import Definitions.hex_e2.hex_89.Def_OAI_Combinatorics_Sensitivity_RecursiveBlocks
import Definitions.hex_0e.hex_c9.Def_OAI_Combinatorics_Sensitivity_RecursiveCandidates
import Definitions.hex_ce.hex_e4.Def_OAI_Combinatorics_Sensitivity_RecursiveDefinitions
import Definitions.hex_42.hex_12.Def_OAI_Combinatorics_Sensitivity_RecursiveFailures
import Definitions.hex_6e.hex_9c.Def_OAI_Combinatorics_Sensitivity_RecursiveProfiles
import Definitions.hex_15.hex_88.Def_OAI_Combinatorics_Sensitivity_RecursiveSets
import Definitions.hex_9d.hex_73.Def_OAI_Combinatorics_Sensitivity_Reindex
import Definitions.hex_c0.hex_16.Def_OAI_Combinatorics_Sensitivity_Tournament
import Definitions.hex_13.hex_7e.Def_OAI_Combinatorics_Sensitivity_TournamentCounts
import Definitions.hex_a8.hex_10.Def_OAI_Combinatorics_Sensitivity_TournamentCyclic
import Definitions.hex_58.hex_9f.Def_OAI_Combinatorics_Sensitivity_Tower
import Definitions.hex_e4.hex_8d.Def_OAI_Combinatorics_Sensitivity_TowerProfiles
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Definitions.hex_64.hex_1a.Def_SensitivitySeparation
import Theorems.hex_6e.hex_47.Thm_OAI_Paper320_Tournament_card_badLabelings_le
import Theorems.hex_18.hex_14.Thm_OAI_Paper320_Tournament_card_internalEdges
import Theorems.hex_9a.hex_f9.Thm_OAI_Paper320_Tournament_card_le_three_of_outdegree_le_one
import Theorems.hex_50.hex_f9.Thm_OAI_Paper320_Tournament_goodLabeling_exists_of_power_bound
import Theorems.hex_0e.hex_c6.Thm_OAI_Paper320_Tournament_labelingConstraint_iff
import Theorems.hex_e9.hex_b0.Thm_OAI_Paper320_ballPredicate_sensitivityAt_zero_le
import Theorems.hex_c4.hex_e6.Thm_OAI_Paper320_blockSensitivityAt_compose_zero_le
import Theorems.hex_51.hex_de.Thm_OAI_Paper320_coupled_profiles_bound
import Theorems.hex_2f.hex_cf.Thm_OAI_Paper320_exists_blockSensitivityAt_family
import Theorems.hex_9d.hex_d8.Thm_OAI_Paper320_finite_certificate_20205
import Theorems.hex_a2.hex_ab.Thm_OAI_Paper320_gateNonsinks_card_of_sink
import Theorems.hex_1f.hex_2b.Thm_OAI_Paper320_initialFamily_joint
import Theorems.hex_1f.hex_bb.Thm_OAI_Paper320_le_blockSensitivityAt_of_family
import Theorems.hex_44.hex_93.Thm_OAI_Paper320_normalized_profiles_step
import Theorems.hex_34.hex_fa.Thm_OAI_Paper320_quantitative_profile_bounds
import Theorems.hex_8d.hex_76.Thm_OAI_Paper320_quantitative_separation
import Theorems.hex_f1.hex_3d.Thm_OAI_Paper320_recursive_joint_one_at
import Theorems.hex_ed.hex_06.Thm_OAI_Paper320_recursive_joint_zero_at
import Theorems.hex_14.hex_c5.Thm_OAI_Paper320_recursive_joint_zero_at_sharp
import Theorems.hex_2f.hex_3d.Thm_OAI_Paper320_recursive_sensitivity_one_at
import Theorems.hex_45.hex_05.Thm_OAI_Paper320_recursive_sensitivity_zero_at
import Theorems.hex_2f.hex_e8.Thm_OAI_Paper320_recursive_sensitivity_zero_at_sharp
import Theorems.hex_5b.hex_1a.Thm_OAI_Paper320_rowClause_repair_cases
import Theorems.hex_9f.hex_75.Thm_OAI_Paper320_sensitivity_orCopies_le
import Theorems.hex_16.hex_b0.Thm_OAI_Paper320_towerFamily_blocks
import Theorems.hex_d3.hex_4d.Thm_OAI_Paper320_tower_four_recurrences
import Theorems.hex_e7.hex_46.Thm_OAI_Paper320_tower_four_recurrences_sharp
import Theorems.hex_de.hex_97.Thm_SensitivityCampaign_baseline
import Theorems.hex_af.hex_b2.Thm_SensitivityCampaign_baseline_arithmetic
import Theorems.hex_06.hex_de.Thm_SensitivityCampaign_finite_certificate
import Theorems.hex_45.hex_ee.Thm_SensitivityCampaign_finite_certificate_log
import Theorems.hex_f7.hex_bd.Thm_SensitivityCampaign_openai_seed_bounds
import Theorems.hex_5c.hex_d5.Thm_SensitivityCampaign_reach_20205
import Definitions.hex_d8.hex_f8.Def_BS2055_Growth
import Definitions.hex_7e.hex_87.Def_BS2055_OAI_Combinatorics_Sensitivity_Composition
import Definitions.hex_29.hex_66.Def_BS2055_OAI_Combinatorics_Sensitivity_FixedCoordinates
import Definitions.hex_fd.hex_40.Def_BS2055_OAI_Combinatorics_Sensitivity_Iterates
import Definitions.hex_b6.hex_0f.Def_BS2055_OAI_Combinatorics_Sensitivity_LabelingConstraints
import Definitions.hex_1c.hex_84.Def_BS2055_OAI_Combinatorics_Sensitivity_Tournament
import Definitions.hex_b3.hex_fe.Def_BS2055_OAI_Combinatorics_Sensitivity_TournamentCounts
import Definitions.hex_14.hex_ad.Def_BS2055_OAI_Combinatorics_Sensitivity_LabelingEvents
import Definitions.hex_04.hex_c7.Def_BS2055_OAI_Combinatorics_Sensitivity_RecursiveDefinitions
import Definitions.hex_2f.hex_77.Def_BS2055_OAI_Combinatorics_Sensitivity_RecursiveBlocks
import Definitions.hex_4e.hex_19.Def_BS2055_Round4_Base
import Definitions.hex_e1.hex_32.Def_BS2055_Round4_PairTransfer



/-! Repeatable threshold amplifier, adapted from Robin Kothari's accepted
Prove2Me 2.05 solution (theorem 4807ab9c-ddde-49d8-83cf-3532a7f795c3),
read 17 October 2026. The threshold reset and block lifting are that source's
construction. The gate max bound is the Round4 refinement of our Sharp proof.
Upstream OpenAI/math source: 1581d4cbdd69a0faf34b2089614fe2a814316a6a,
Apache-2.0. Attribution is retained; no independent novelty claim is made. -/
namespace OAI.Paper320.Round4
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

abbrev H : ℕ := 12000000
abbrev K : ℕ := 2*H+1
abbrev C : ℕ := 2647
abbrev L : ℕ := 52468059740658586190783040462
abbrev B : ℕ := K^8
def tournament : Tournament K := cyclicTournament H

theorem labeling_nonempty : Nonempty (Labeling tournament 3 34) := by
  apply labeling_exists_of_space
  · norm_num
  · norm_num [K, H, Nat.choose]
  · change K^34 * 3^34 < 3^561
    decide

def labeling : Labeling tournament 3 34 := Classical.choice labeling_nonempty

def clip (i : Fin 4) : Fin 3 := ⟨min i.val 2, by omega⟩





def extend {I : Type} (F : Fin 3 → (I → Bool) → Bool) (q : Fin 4) := F (clip q)


def step {I : Type} (F : Fin 3 → (I → Bool) → Bool) :
    Fin 3 → ((Fin K × Fin 3) × I → Bool) → Bool :=
  recursiveFamily tournament labeling.label (extend F)



def profiles : ℕ → (Fin 3 → Fin 3 → ℕ) × (Fin 3 → Fin 3 → ℕ)
  | 0 => (Z0, Y0 C)
  | d+1 =>
    let (z,y) := profiles d
    (fun i j => 33*z 2 2 + max
      (y (Fin.rev j) (Fin.rev i) + y (Fin.rev j) 2) (3*y (Fin.rev j) 2),
     fun i j => H*z (Fin.rev j) (Fin.rev i) + 3*y 2 2)







abbrev LevelCoord (I : Type) : ℕ → Type
  | 0 => Fin 3 × I
  | d+1 => (Fin K × Fin 3) × LevelCoord I d
instance levelFintype (I : Type) [Fintype I] (d : ℕ) : Fintype (LevelCoord I d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype (Fin 3 × I))
  | succ d ih => exact inferInstanceAs (Fintype ((Fin K × Fin 3) × LevelCoord I d))
def levels {I : Type} (g : (I → Bool) → Bool) :
    (d : ℕ) → Fin 3 → (LevelCoord I d → Bool) → Bool
  | 0 => base g
  | d+1 => step (levels g d)



def amplify {I : Type} (g : (I → Bool) → Bool) : (LevelCoord I 8 → Bool) → Bool :=
  levels g 8 1


def stepBlocks {I : Type} {F : Fin 3 → (I → Bool) → Bool} {n : ℕ}
    (w : Blocks F n) : Blocks (step F) (K*n) where
  zero q := recursiveFamily_zero tournament labeling.label (extend F) (by norm_num)
    (fun j => w.zero (clip j)) q
  sets i := rowLift (finProdFinEquiv.symm i).1 (w.sets (finProdFinEquiv.symm i).2)
  nonempty i := by
    obtain ⟨a, ha⟩ := w.nonempty (finProdFinEquiv.symm i).2
    exact ⟨(((finProdFinEquiv.symm i).1,0),a), (mem_rowLift _ _ _).mpr ⟨rfl,ha⟩⟩
  disjoint := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hi := (mem_rowLift _ _ _).mp hp
    have hj := (mem_rowLift _ _ _).mp hq
    have he : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1 := hi.1.symm.trans hj.1
    have hne : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
      intro he'
      exact hij (finProdFinEquiv.symm.injective (Prod.ext he he'))
    exact Finset.disjoint_left.mp (w.disjoint _ _ hne) hi.2 hj.2
  on q i := recursiveFamily_rowLift tournament labeling.label (extend F)
    (fun j => w.zero (clip j)) _ (fun j => w.on (clip j) _) _ q
def levelsBlocks {I : Type} {g : (I → Bool) → Bool} {n : ℕ}
    (w : Blocks (fun _ : Fin 1 => g) n) : (d : ℕ) → Blocks (levels g d) (K^d*n)
  | 0 => by simpa [levels] using baseBlocks g w
  | d+1 => by
    simpa [levels, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      stepBlocks (levelsBlocks w d)
def amplifyBlocks {I : Type} {g : (I → Bool) → Bool} {n : ℕ}
    (w : Blocks (fun _ : Fin 1 => g) n) : Blocks (fun _ : Fin 1 => amplify g) (B*n) where
  zero _ := (levelsBlocks w 8).zero 1
  sets := (levelsBlocks w 8).sets
  nonempty := (levelsBlocks w 8).nonempty
  disjoint := (levelsBlocks w 8).disjoint
  on _ := (levelsBlocks w 8).on 1

abbrev IterCoord : ℕ → Type
  | 0 => Fin 1
  | m+1 => LevelCoord (IterCoord m) 8
instance iterFintype (m : ℕ) : Fintype (IterCoord m) := by
  induction m with
  | zero => exact inferInstanceAs (Fintype (Fin 1))
  | succ m ih => exact levelFintype (IterCoord m) 8
def iter : (m : ℕ) → (IterCoord m → Bool) → Bool
  | 0 => fun x => x 0
  | m+1 => amplify (iter m)
def iterBlocks : (m : ℕ) → Blocks (fun _ : Fin 1 => iter m) (B^m)
  | 0 => {
      zero := fun _ => rfl
      sets := fun _ => {0}
      nonempty := fun _ => Finset.singleton_nonempty _
      disjoint := by
        intro i j hij
        have he : i = j := by
          apply Fin.ext
          have hi := i.isLt
          have hj := j.isLt
          simp only [pow_zero] at hi hj
          omega
        exact (hij he).elim
      on := by intro q i; simp [iter, OAI.Paper320.flip] }
  | m+1 => by simpa [iter, pow_succ, Nat.mul_comm] using amplifyBlocks (iterBlocks m)



end
end OAI.Paper320.Round4


