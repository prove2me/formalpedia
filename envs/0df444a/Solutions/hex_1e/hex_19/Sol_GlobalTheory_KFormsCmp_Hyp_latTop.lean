-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.Hyp.latTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:15:54.625948+00:00
-- url     : https://prove2.me/submissions/c46fa3bd-336b-43cd-b7b0-21567153ca92

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_84.hex_70.Thm_GlobalTheory_KFormsCmp_Ext_mul
import Theorems.hex_90.hex_47.Thm_GlobalTheory_KFormsCmp_Hyp_pi
import Theorems.hex_31.hex_49.Thm_GlobalTheory_KFormsCmp_Hyp_topM_G
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {D : D7} {u : D.what₂.Word} {μ : D.what₂.Tup} (T : ChainData D u μ)
  (abelian₂ : HeightOneSpectrum (𝓞 T.X.E) → Submodule (𝓞 T.X.E) (Sp T.X.E (AmbientLatticeAvoidance.rkTop D.R)))
  (dep : HeightOneSpectrum (𝓞 T.X.E) → ℕ)
variable {T abelian₂ dep}
namespace GlobalTheory.KFormsCmp
namespace Hyp
theorem _root_.solution (H : Hyp T) (hS : TopSame T abelian₂ dep) (P : T.SB) (x : Sp T.X.E (D.R.N D.R.m)) :
    x ∈ AmbientLatticeAvoidance.latTop T.Pr D.R (D.R.N D.R.m) ((T.Pr.piT T.w : 𝓞 T.X.E) : T.X.E) abelian₂ P.1 ↔ x ∈ topM T D.R.m P := by
  classical
  unfold AmbientLatticeAvoidance.latTop
  split_ifs with hw
  · rw [H.topM_G P hw]
    rfl
  · show _ ↔ T.InTopLat _ P x
    unfold ChainData.InTopLat
    rw [if_neg hw, (hS P).1]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : ((T.Pr.piT T.w : 𝓞 T.X.E) : T.X.E) ≠ 0 := fun h0 => H.pi P (by
        rw [show T.Pr.piT T.w = 0 from RingOfIntegers.ext h0]
        exact zero_mem _)
      have := (IntAt.coe P.1 (T.Pr.piT T.w)).mul h
      rwa [show algebraMap (𝓞 T.X.E) T.X.E (T.Pr.piT T.w) = ((T.Pr.piT T.w : 𝓞 T.X.E) : T.X.E) from rfl,
        mul_inv_cancel_left₀ h0] at this
    · have := h.div_of_notMem (H.pi P)
      rwa [div_eq_inv_mul] at this
end Hyp
end GlobalTheory.KFormsCmp
