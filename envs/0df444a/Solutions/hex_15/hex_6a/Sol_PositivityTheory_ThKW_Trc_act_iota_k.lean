-- Prove2me | solution 1 for PositivityTheory.ThKW.Trc.act_iota_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:08:36.63695+00:00
-- url     : https://prove2.me/submissions/edc8ec79-aa25-4948-b949-5f0e51ef8ba2

import Definitions.hex_ac.hex_db.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutTraceA
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_97.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutDef
import Definitions.hex_2f.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_GamQFEqOneIffK
import Definitions.hex_c2.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutLat
import Definitions.hex_c8.hex_69.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_IsStdCharFOfIsGoodK
import Definitions.hex_18.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_HermitianFormSelfadjointGlobal
import Definitions.hex_2e.hex_72.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutSer
import Definitions.hex_dd.hex_52.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_RedWpAutTraceA
import Theorems.hex_39.hex_3b.Thm_PositivityTheory_ThKW_Trc_iota_fin_k
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c7.hex_18.Thm_P2M_PositivityTheory_ThKW_Trc_actOF_zero__375ddfe60650
import Theorems.hex_e1.hex_aa.Thm_PositivityTheory_ThKW_TauSpanIdentities_finIdem_add_iota
import Theorems.hex_73.hex_8d.Thm_PositivityTheory_ThKW_TauSpanIdentities_finIdem_smul_of_real
import Theorems.hex_b5.hex_68.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_actOF_k
import Theorems.hex_21.hex_22.Thm_PositivityTheory_ThKW_TauSpanIdentities_piWF_iotaVF
import Theorems.hex_74.hex_66.Thm_PositivityTheory_ThKW_finIdem_add_iota
import Theorems.hex_c5.hex_0c.Thm_PositivityTheory_ThKW_finIdem_smul_of_real
import Theorems.hex_42.hex_e4.Thm_PositivityTheory_ThKW_piWF_actOF_k
import Theorems.hex_ee.hex_01.Thm_PositivityTheory_ThKW_piWF_iotaVF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW PositivityTheory.ThKW.Trc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
variable {g : GAF σ JS} {h : GAF σ JT} {a : Matrix (Fin nS) (Fin nS) E} {b : Matrix (Fin nT) (Fin nT) E}
namespace PositivityTheory.ThKW.Trc
theorem _root_.solution (C : _root_.PositivityTheory.ThKW.Ctx_k σ B JS JT ξ₀ θ ι) (v : IxF F nS nT → ℂ) :
    actOF σ JS JT g⁻¹ h⁻¹ (iotaVF ι v) = iotaVF ι (mMF σ JS JT θ (g⁻¹, h⁻¹) *ᵥ v) := by
  have e := finIdem_add_iota C.chart (actOF σ JS JT g⁻¹ h⁻¹ (iotaVF ι v))
  rw [← actOF_smul, finIdem_smul_of_real (_root_.PositivityTheory.ThKW.Trc.iota_fin_k C v), actOF_zero', zero_add, _root_.PositivityTheory.ThKW.piWF_actOF_k C,
    piWF_iotaVF C.chart] at e
  exact e
end PositivityTheory.ThKW.Trc
