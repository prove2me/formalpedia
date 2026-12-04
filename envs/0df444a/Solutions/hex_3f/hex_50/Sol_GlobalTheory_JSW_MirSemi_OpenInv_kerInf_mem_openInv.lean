-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.OpenInv.kerInf_mem_openInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:33:54.790626+00:00
-- url     : https://prove2.me/submissions/8d73287d-4442-46bd-a2ca-6332269594b3

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_30.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanKernelSpanCuspFormRightInvariantOpen
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirSemi GlobalTheory.JSW.MirSemi.OpenInv
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.MirSemi.OpenInv
theorem _root_.solution {F : GA E a → ℂ} (hF : F ∈ openInv E a) {X : Type} [MeasurableSpace X]
    (ν : Measure X) (k : X → ℂ) (γ : X → GL (Fin a) (Cinf E)) : kerInf ν k γ F ∈ openInv E a := by
  refine Subgroup.isOpen_mono (H₁ := invSub F) ?_ (show IsOpen (invSub F : Set (GL (Fin a) (Af E))) from hF)
  intro u hu g
  change ∫ x, k x * F (g * finGL E a u * infGL E a (γ x)) ∂ν = ∫ x, k x * F (g * infGL E a (γ x)) ∂ν
  congr 1; funext x
  rw [mul_assoc, ← infGL_comm, ← mul_assoc, hu]
end GlobalTheory.JSW.MirSemi.OpenInv
