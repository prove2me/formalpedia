-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isPol_qdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:24:51.773498+00:00
-- url     : https://prove2.me/submissions/41a24190-91af-4674-b90e-9ae45f2d7e7e

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_41.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_add
import Theorems.hex_cc.hex_cf.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_mul
import Theorems.hex_43.hex_35.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isPol_const
import Theorems.hex_67.hex_ae.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isPol_id
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsPol_add
import Theorems.hex_65.hex_7b.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsPol_mul
import Theorems.hex_a2.hex_93.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isPol_sum
import Theorems.hex_5d.hex_90.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isPol_ofFn
import Theorems.hex_7c.hex_22.Thm_GlobalTheory_CompanionTheory_RgExhHecke_CayleyOm_PolF_add
import Theorems.hex_33.hex_ce.Thm_GlobalTheory_CompanionTheory_RgExhHecke_CayleyOm_PolF_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open Formalism.REAL (GlRel qdet qminor Tm)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh CompanionTheory.RgExh.Hk
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgExhHecke GlobalTheory.CompanionTheory.RgExhHecke.BackProof
variable {M : Type} [AddCommGroup M] [Module ℂ M]
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) : IsPol (qdet E) := by
  unfold qdet qminor
  refine isPol_sum _ _ fun σ => (isPol_const _).mul (isPol_ofFn _ _ fun k => ?_)
  unfold Tm
  refine IsPol.add ?_ (isPol_const _)
  split_ifs
  · simpa [map_sub, sub_eq_add_neg] using isPol_id.add (isPol_const (-(algebraMap ℂ (Module.End ℂ M) (k : ℂ))))
  · exact isPol_const 0
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
