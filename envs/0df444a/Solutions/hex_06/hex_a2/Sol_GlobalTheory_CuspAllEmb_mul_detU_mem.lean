-- Prove2me | solution 1 for GlobalTheory.CuspAllEmb.mul_detU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:41:06.916415+00:00
-- url     : https://prove2.me/submissions/a1c4f847-353b-48bb-9d84-500ba0b98159

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCuspOfVanishOn
import Definitions.hex_88.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedIsSecZeroKeySection
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdIndepOfLawsM
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReading
import Theorems.hex_0e.hex_73.Thm_GlobalTheory_CuspAllEmb_ss_mul
import Theorems.hex_78.hex_f3.Thm_GlobalTheory_CuspAllEmb_isSec_detPow
import Theorems.hex_f0.hex_bf.Thm_GlobalTheory_CuspAllEmb_mem_holSub
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_74.hex_49.Thm_GlobalTheory_HolEval_mem_holSub
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_cc.hex_66.Thm_P2M_GlobalTheory_AnVal_AnFr___add_7e58f427dd4e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspAllEmb
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
namespace GlobalTheory.CuspAllEmb
theorem _root_.solution (hf : 1 < Module.finrank ℚ E / 2) {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (m : ℤ)
    (hdet : ∀ k, ∀ γ ∈ (U.X k).Γ, (γ : Matrix (Fin r) (Fin r) E).det ^ m = 1) {la la' : ∀ k, Wt (U.X k).Ψ r}
    (e : ∀ k, la' k = la k + fun _ _ => m) (h : ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (la k) γ = 1)
    (h' : ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (la' k) γ = 1) {P : FDSec U.X} (hP : P ∈ holSub0 U.X la) :
    P * detU U m ∈ holSub0 U.X la' := by
  refine ⟨(mem_holSub _ _ _).2 fun k => ?_, fun k x hx => ?_⟩
  · rw [e k]
    refine ss_mul _ hf ((mem_holSub _ _ _).1 hP.1 k) (isSec_detPow _ m (hdet k) fun γ hγ => ?_)
    have := h' k γ hγ
    rwa [e k, (U.X k).χ_add _ _ γ hγ, h k γ hγ, one_mul] at this
  · show P k x * _ = 0
    rw [hP.2 k x hx, zero_mul]
end GlobalTheory.CuspAllEmb
