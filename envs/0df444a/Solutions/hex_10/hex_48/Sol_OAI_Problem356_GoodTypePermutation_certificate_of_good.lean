-- Prove2me | solution 1 for OAI.Problem356.GoodTypePermutation.certificate_of_good
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T22:16:07.735827+00:00
-- url     : https://prove2.me/submissions/df374540-ae0f-467f-8f9d-327770b05cb7

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit
import Definitions.hex_ff.hex_6d.Def_OAI_Analysis_CoulombTransport_HessianCLM
import Definitions.hex_b3.hex_c9.Def_OAI_Analysis_CoulombTransport_CoulombCalculus
import Definitions.hex_3c.hex_86.Def_OAI_Analysis_CoulombTransport_StationaryEquation
import Definitions.hex_08.hex_ed.Def_OAI_Analysis_CoulombTransport_HessianMatrix
import Definitions.hex_83.hex_85.Def_OAI_Analysis_CoulombTransport_CoulombCoercivity
import Definitions.hex_1f.hex_26.Def_OAI_Analysis_CoulombTransport_LocalCertificate
import Definitions.hex_e6.hex_6d.Def_OAI_Analysis_CoulombTransport_StationaryMap
import Definitions.hex_f0.hex_45.Def_OAI_Analysis_CoulombTransport_LocalBranchMeasure
import Definitions.hex_10.hex_5e.Def_OAI_Analysis_CoulombTransport_SmoothPushforward
import Definitions.hex_1a.hex_fc.Def_OAI_Analysis_CoulombTransport_GluedCertificate
import Definitions.hex_b5.hex_64.Def_OAI_Analysis_CoulombTransport_GoodTypePermutation

open OAI OAI.Problem356 OAI.Problem356.GoodTypePermutation
open scoped ENNReal
variable {U : Fin 5 → Set E3} {v : Fin 5 → E3 → ℝ}
  {Contact : Triple → Prop}
theorem h41_cost12 (x y z : E3) : coulombCost (x, (y, z)) = coulombCost (y, (x, z)) := by
  simp only [coulombCost, tripleFst, tripleSnd, tripleThd, invDistance, norm_sub_rev x y]
  ring

theorem h41_cost23 (x y z : E3) : coulombCost (x, (y, z)) = coulombCost (x, (z, y)) := by
  simp only [coulombCost, tripleFst, tripleSnd, tripleThd, invDistance, norm_sub_rev y z]
  ring

theorem solution
    (hperm : ∀ {x y z a b c : E3}, List.Perm [x, y, z] [a, b, c] →
      Contact (x, (y, z)) → Contact (a, (b, c)))
    (h012 : LocalTypeCertificate U v Contact 0 1 2)
    (h034 : LocalTypeCertificate U v Contact 0 3 4)
    (i j k : Fin 5) (hgood : CenterCertificate.Good i j k) :
    LocalTypeCertificate U v Contact i j k := by
  have s12 : ∀ {a b c : Fin 5}, LocalTypeCertificate U v Contact a b c →
      LocalTypeCertificate U v Contact b a c := by
    intro a b c h x hx y hy z hz
    obtain ⟨h1, h2⟩ := h y hy x hx z hz
    rw [← h41_cost12, show v a y + v b x + v c z = v b x + v a y + v c z by ring] at h1 h2
    exact ⟨h1, fun he => hperm (List.Perm.swap x y [z]) (h2 he)⟩
  have s23 : ∀ {a b c : Fin 5}, LocalTypeCertificate U v Contact a b c →
      LocalTypeCertificate U v Contact a c b := by
    intro a b c h x hx y hy z hz
    obtain ⟨h1, h2⟩ := h x hx z hz y hy
    rw [← h41_cost23, show v a x + v b z + v c y = v a x + v c y + v b z by ring] at h1 h2
    exact ⟨h1, fun he => hperm (List.Perm.cons x (List.Perm.swap y z [])) (h2 he)⟩
  have key : ∀ i j k : Fin 5, CenterCertificate.Good i j k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨ (i = 2 ∧ j = 1 ∧ k = 0) ∨
      (i = 0 ∧ j = 3 ∧ k = 4) ∨ (i = 3 ∧ j = 0 ∧ k = 4) ∨ (i = 0 ∧ j = 4 ∧ k = 3) ∨
      (i = 4 ∧ j = 0 ∧ k = 3) ∨ (i = 3 ∧ j = 4 ∧ k = 0) ∨ (i = 4 ∧ j = 3 ∧ k = 0) := by
    unfold CenterCertificate.Good
    decide
  rcases key i j k hgood with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact h012
  · exact s12 h012
  · exact s23 h012
  · exact s12 (s23 h012)
  · exact s23 (s12 h012)
  · exact s12 (s23 (s12 h012))
  · exact h034
  · exact s12 h034
  · exact s23 h034
  · exact s12 (s23 h034)
  · exact s23 (s12 h034)
  · exact s12 (s23 (s12 h034))

