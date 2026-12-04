-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Aeis.height_pos_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:09:10.669597+00:00
-- url     : https://prove2.me/submissions/56ef7ec6-716e-424f-9c94-9e7357a69dc7

import Definitions.hex_7a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactStandardMaximal
import Definitions.hex_d0.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightContinuousPos
import Definitions.hex_3f.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinSeriesConvergent
import Definitions.hex_19.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinHeckeFunctional
import Definitions.hex_b3.hex_12.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicEisensteinSeries_GodementSumW
import Theorems.hex_8d.hex_71.Thm_PositivityTheory_SiegelWeilFormula_Aeis_isCompact_K_w
import Theorems.hex_24.hex_6e.Thm_GlobalTheory_CompanionTheory_Iwasawa_continuous_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open GlobalTheory.Doubling (absE)
open GlobalTheory.CompanionTheory.GodementH
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Aeis
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
namespace PositivityTheory.SiegelWeilFormula.Aeis
theorem _root_.solution {B : Base F E} (hB : B.IsGood σ) {b : GL (Fin n ⊕ Fin n) E} {K : Subgroup (G2 σ Y)} {a : G2 σ Y → ℝ}
    (hK : IsStdK (σ := σ) (Y := Y) B b K) (ha : IsHgt K a) : Continuous a ∧ ∀ x, 0 < a x :=
  GlobalTheory.CompanionTheory.Iwasawa.continuous_pos (isCompact_K_w hB hK) ha
end PositivityTheory.SiegelWeilFormula.Aeis
