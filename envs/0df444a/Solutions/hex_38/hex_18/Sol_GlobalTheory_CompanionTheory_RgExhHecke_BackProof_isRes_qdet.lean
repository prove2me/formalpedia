-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RgExhHecke.BackProof.isRes_qdet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:43:50.532486+00:00
-- url     : https://prove2.me/submissions/6a016628-67db-410a-a215-447234fe4155

import Mathlib
import Definitions.hex_20.hex_25.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_BackStable
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9b.hex_0d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_QuantumDeterminantTensorStatement
import Definitions.hex_60.hex_ab.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CayleyHamiltonStatementStatement
import Definitions.hex_39.hex_70.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeNonVanishingStatement
import Definitions.hex_e7.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeBackward
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_zero
import Theorems.hex_41.hex_13.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_add
import Theorems.hex_cc.hex_cf.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_IsRes_mul
import Theorems.hex_95.hex_a6.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_algebraMap
import Theorems.hex_a3.hex_60.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_sign
import Theorems.hex_a1.hex_27.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_sum
import Theorems.hex_e0.hex_bf.Thm_GlobalTheory_CompanionTheory_RgExhHecke_BackProof_isRes_ofFn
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
variable {M : Type} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
namespace GlobalTheory.CompanionTheory.RgExhHecke.BackProof
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → Module.End ℂ M) (E' : Fin n → Fin n → Module.End ℂ S)
    (h : ∀ a b, IsRes S (E a b) (E' a b)) (x : ℂ) : IsRes S (qdet E x) (qdet E' x) := by
  unfold qdet qminor
  refine isRes_sum _ _ _ fun σ => (isRes_sign _).mul (isRes_ofFn _ _ _ fun k => ?_)
  unfold Tm
  refine IsRes.add ?_ (h _ _)
  split_ifs
  · exact isRes_algebraMap _
  · exact isRes_zero
end GlobalTheory.CompanionTheory.RgExhHecke.BackProof
