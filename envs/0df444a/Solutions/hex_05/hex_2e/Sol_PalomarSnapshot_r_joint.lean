-- Prove2me | solution 1 for PalomarSnapshot.r_joint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:21:27.574263+00:00
-- url     : https://prove2.me/submissions/4c7a1228-5c74-4b5a-ad7c-5bc120ddfa62

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_6c.hex_58.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_joint


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution :
    AnalyticOnNhd ℂ (fun p : Option (ι ⊕ ι) → ℂ =>
      regR (p none) (fun i => p (some (.inl i))) (fun i => p (some (.inr i))))
      {p | ∀ i, p (some (.inr i)) ∈ slitPlane} := by
  exact DirichletTransform.analyticOnNhd_regCarlsonRSlit_joint
end PalomarSnapshot
