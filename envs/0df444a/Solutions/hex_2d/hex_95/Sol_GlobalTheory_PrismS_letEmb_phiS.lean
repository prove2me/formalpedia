-- Prove2me | solution 1 for GlobalTheory.PrismS.letEmb_phiS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:02:59.154212+00:00
-- url     : https://prove2.me/submissions/382a0d4b-b5ca-4376-a8a3-3d440bd663d5

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbWInjective
import Definitions.hex_3f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfMapEqZero
import Definitions.hex_94.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicIntegersEqWittZetaSubOneStatement
import Definitions.hex_f7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueUnramifiedIntegersCoordsBasisStatement
import Definitions.hex_6c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachInclusionPowerSeriesIntoOneTmulAinfStatement
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_a5.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinf
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPlaceEmb
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_d6.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWachPrismOverIntegers
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act
import Theorems.hex_5d.hex_5e.Thm_GlobalTheory_PrismS_map_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Prism GlobalTheory.Cyc PowerSeries
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PrismS
variable {l : ℕ} [hl : Fact l.Prime]
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {LL : FinExt l} {Γ : GamS P K s LL}
namespace GlobalTheory.PrismS
theorem _root_.solution (x : (WK K)⟦X⟧) :
    letEmb Γ.emb (phiS (sigW P K) x) = letφ (phi l ↥(OL LL)) (letEmb Γ.emb x) := by
  funext i
  change PowerSeries.map (embW (Γ.emb i)).toRingHom (PowerSeries.map (sigW P K).toRingHom (act l _ _ x)) =
    act l _ _ (PowerSeries.map (embW (Γ.emb (i - 1))).toRingHom x)
  rw [← map_act, ← RingHom.comp_apply, ← PowerSeries.map_comp]
  congr 2
  have h := Γ.emb_σ (i - 1)
  rw [sub_add_cancel] at h
  exact RingHom.ext fun w => Subtype.ext (AlgHom.congr_fun h (w : ↥(K0 K)))
end GlobalTheory.PrismS
