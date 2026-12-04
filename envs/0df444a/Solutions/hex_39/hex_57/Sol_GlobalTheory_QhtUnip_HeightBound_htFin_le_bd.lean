-- Prove2me | solution 1 for GlobalTheory.QhtUnip.HeightBound.htFin_le_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:28:15.211931+00:00
-- url     : https://prove2.me/submissions/6042affa-3a4d-48f6-bd8c-48c966609ab8

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_0f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ConjTransposeBoostMulSignatureMulBoost
import Definitions.hex_6f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightBoundedOfBoundedEntries
import Theorems.hex_60.hex_66.Thm_GlobalTheory_QhtUnip_HeightBound_absFin_le_bd
import Theorems.hex_9a.hex_df.Thm_GlobalTheory_AdelicU_normFin_le_iff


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
noncomputable section
open GlobalTheory GlobalTheory.QhtUnip GlobalTheory.QhtUnip.HeightBound
variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
variable {n : ℕ}
namespace GlobalTheory.QhtUnip.HeightBound
theorem _root_.solution {S : Finset (Pl F)} {c : ℝ≥0} (hc : 1 ≤ c) (g : GL (Fin n) (AE F E))
    (hg : ∀ i j, (g : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c)
    (hg' : ∀ i j, ((g⁻¹ : GL (Fin n) (AE F E)) : Matrix (Fin n) (Fin n) (AE F E)) i j ∈ bddA E S c) (v : Pl F) :
    htFin F v (Formalism.UG.bc (compFin F E v) g) ≤ c := by
  refine max_le hc (max_le ((normFin_le_iff F v).2 fun i j => absFin_le_bd hc (hg i j) v)
    ((normFin_le_iff F v).2 fun i j => ?_))
  rw [← map_inv]
  exact absFin_le_bd hc (hg' i j) v
end GlobalTheory.QhtUnip.HeightBound
