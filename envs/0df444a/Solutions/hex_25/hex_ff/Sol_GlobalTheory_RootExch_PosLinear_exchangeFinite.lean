-- Prove2me | solution 1 for GlobalTheory.RootExch.PosLinear.exchangeFinite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:07:04.484555+00:00
-- url     : https://prove2.me/submissions/29ff811d-83ff-4880-8934-3375862abdff

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuous
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Definitions.hex_e9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentityStatement
import Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
import Theorems.hex_4f.hex_21.Thm_GlobalTheory_RootExch_PosLinear_eqv_moveL
import Theorems.hex_45.hex_0a.Thm_GlobalTheory_RootExch_PosLinear_eqv_perF
import Theorems.hex_01.hex_83.Thm_GlobalTheory_RootExch_PosLinear_exch_finite
import Theorems.hex_b0.hex_d9.Thm_GlobalTheory_RootExch_PosLinear_lvl_moveL
import Theorems.hex_54.hex_0f.Thm_GlobalTheory_RootExch_PosLinear_lvl_perF
import Theorems.hex_7f.hex_55.Thm_GlobalTheory_RootExch_PosLinear_period_eq
import Theorems.hex_29.hex_21.Thm_GlobalTheory_RootExch_toPos_rTr
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem solution (D : D7) : ExchangeFinite D := by
  intro A B ι P ψ hψ _ μ 𝓕 _ ν 𝓝 hν s hs φ F _ hF _ ε hε hap m _ i hi
  have e : (fun u : P.bes.Ex ε i => P.bes.toPos ε m (i.1 + 1) (P.period ψ μ 𝓕 ν 𝓝 s φ) (rTr B (u : GA D B) F)) =
      fun u : P.bes.Ex ε i => exL P.bes ε m ((List.finRange (P.bes.ρ + 1)).filter fun j => decide (i.1 + 1 ≤ j.1))
        (moveL P (List.finRange P.n) (perF P.bes ψ μ 𝓕 ν 𝓝 s φ F)) ((u : GA D B) * 1) := by
    funext u
    rw [mul_one, ← period_eq]
    exact congrFun (toPos_rTr P.bes ε m (i.1 + 1) _ F) u
  rw [e]
  exact exch_finite P.bes hψ hε m (lvl_moveL P _ (lvl_perF _ _ _ _ _ _ _ _ hF))
    (eqv_moveL P ψ _ (fun a _ => hap a) (eqv_perF _ hψ μ 𝓕 hν hs φ hF ε)) i hi _
    (fun j hj => of_decide_eq_true (List.mem_filter.1 hj).2) 1
