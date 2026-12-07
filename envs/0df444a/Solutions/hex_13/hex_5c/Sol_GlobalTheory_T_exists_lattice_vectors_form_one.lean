-- Prove2me | solution 1 for GlobalTheory.T.exists_lattice_vectors_form_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:56:57.435833+00:00
-- url     : https://prove2.me/submissions/e552a637-e79a-4a8b-876e-3f80c29d95af

import Mathlib
import Definitions.hex_cf.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOne
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_03.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncMatTranspose
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeVectorsFormOneStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_db.hex_99.Thm_GlobalTheory_FormOne_exists_sum_form_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n : ℕ) (X : Spc F E n) (r s : ℕ), X.IsHerm σ B r s → 0 < n →
    ∃ (m : ℕ) (x y : Fin m → Fin n → E), (∀ i, x i ∈ X.L ∧ y i ∈ X.L) ∧ ∑ i, form σ X.J (x i) (y i) = 1 := by
  first | exact @GlobalTheory.FormOne.exists_sum_form_eq_one | exact GlobalTheory.FormOne.exists_sum_form_eq_one | (intros; apply GlobalTheory.FormOne.exists_sum_form_eq_one <;> assumption)
end _root_.GlobalTheory.T
