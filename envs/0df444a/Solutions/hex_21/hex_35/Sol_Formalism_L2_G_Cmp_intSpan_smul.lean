-- Prove2me | solution 1 for Formalism.L2.G.Cmp.intSpan_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:25:43.546654+00:00
-- url     : https://prove2.me/submissions/1a709769-5fe7-4f30-9e0a-e471dd2bf5ce

import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (w : D.what₂.places.Pl) {n : ℕ} (lam : D.what₂.Tau → DomWeight n) (a : D.what₂.LL)
    (ha : a ∈ intW D.what₂.places w) {P : MvPolynomial (D.what₂.Tau × Fin n × Fin n) ℂ} (hP : P ∈ IntSpan D w lam) :
    D.what₂.embLL a • P ∈ IntSpan D w lam := by
  unfold IntSpan at hP ⊢
  induction hP using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨r, f, hr, hf, rfl⟩ := hp
    refine AddSubgroup.subset_closure ⟨a * r, f, mul_mem ha hr, hf, ?_⟩
    rw [map_mul, mul_smul]
  | zero =>
    rw [smul_zero]
    exact zero_mem _
  | add p q _ _ hp hq =>
    rw [smul_add]
    exact add_mem hp hq
  | neg p _ hp =>
    rw [smul_neg]
    exact neg_mem hp
end Formalism.L2.G.Cmp
