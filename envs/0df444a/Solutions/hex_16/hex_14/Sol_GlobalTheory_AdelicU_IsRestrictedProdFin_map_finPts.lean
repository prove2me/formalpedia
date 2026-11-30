-- Prove2me | solution 1 for GlobalTheory.AdelicU.IsRestrictedProdFin.map_finPts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:42:39.955463+00:00
-- url     : https://prove2.me/submissions/cb5672ad-3d5c-4274-86da-1cb944ad5652

import Mathlib
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_57.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyAlgebraMapMemIntegers
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Theorems.hex_67.hex_0a.Thm_GlobalTheory_AdelicU_finPtsEquiv_apply
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct ENNReal NNReal
open NumberField IsDedekindDomain MeasureTheory MeasureTheory.Measure Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.RestrMeas
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
variable (L : Submodule (𝓞 E) (Fin n → E))
variable [Submodule.IsLattice E L]
variable {σ J L} {S : Finset (HeightOneSpectrum (𝓞 F))} {μa : ∀ w, Measure (GArch σ J w)}
  {μf : ∀ v, Measure (GLoc σ J v)} {νf : ∀ v : {v // v ∉ S}, Measure (GLoc σ J v)} {μ μ' : Measure (GAd σ J)}
omit [Submodule.IsLattice E L]
namespace GlobalTheory.AdelicU
namespace IsRestrictedProdFin
theorem _root_.solution {ν : Measure (GFin σ J)} (h : IsRestrictedProdFin σ J L μf ν) :
    IsRestrictedProdFinPts σ J L μf (ν.map (finPtsEquiv σ J)) := by
  unfold IsRestrictedProdFin IsHaarProdFin at h
  unfold IsRestrictedProdFinPts IsHaarProdFin
  refine IsHaarProd.map h (finPtsEquiv σ J) (fun w _ => w.elim) (fun v y => ?_)
  show proj σ J v (finPtsEquiv σ J y : GAd σ J) = projFinLoc σ J v y
  rw [finPtsEquiv_apply, proj_ofFin]
end IsRestrictedProdFin
end GlobalTheory.AdelicU
