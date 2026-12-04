-- Prove2me | solution 1 for GlobalTheory.DiscSMO.indOp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:09:20.547736+00:00
-- url     : https://prove2.me/submissions/9ab01a9a-9740-4c50-88ca-7a817205c23a

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehDataUnique
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteSpectrumOfResidual
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_f3.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieDerivativeInducedTensorForms
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_1c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IwasawaDecompositionSmoothNearOneStatement
import Definitions.hex_3c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEvalSum
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqOfIsLocCompGL
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_DiscSMO_isTensorOf_id
import Theorems.hex_56.hex_1e.Thm_GlobalTheory_DiscSMO_IsTensorOf_indOp_levi
import Theorems.hex_aa.hex_b6.Thm_GlobalTheory_DiscSMO_ext_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec
open scoped ContDiff
open GlobalTheory GlobalTheory.DiscSMO
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a c N : ℕ} {n : Fin c → ℕ}
  {π π' : ∀ i, CuspSub E (n i)}
variable {h : ∑ i, n i = N}
namespace GlobalTheory.DiscSMO
theorem _root_.solution {φ : Sm E N} (hφ : φ ∈ indForms h π) : indOp h 1 φ.1 = φ.1 :=
  ext_res (fun _ hu => isTensorOf_id.indOp_left hφ hu) hφ.1 fun _ hy => isTensorOf_id.indOp_levi hφ hy
end GlobalTheory.DiscSMO
