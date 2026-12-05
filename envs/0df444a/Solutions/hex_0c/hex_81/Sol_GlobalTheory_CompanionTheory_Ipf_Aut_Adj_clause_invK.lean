-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ipf.Aut.Adj.clause_invK
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:24.796884+00:00
-- url     : https://prove2.me/submissions/36d23c62-a146-4c90-87b3-1b01329670c6

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesPureInnerProductsTensorProduct
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRealIntertwinerContractionOnePlace
import Definitions.hex_86.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVectorsSubspaceStableSobolevFormDerivStatement
import Definitions.hex_6c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteSeriesModelUnitaryIrreducibleOrthonormalStatement
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_18.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_GvPairOfOrbitDerivCont
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_4d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinerAdjointIsRealThetaIntertwine
import Theorems.hex_32.hex_6a.Thm_GlobalTheory_Chain_RealIt_tensorLaw
import Theorems.hex_52.hex_96.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_actS_coe
import Theorems.hex_1e.hex_e0.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_coe_update
import Theorems.hex_96.hex_ab.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_ell_act
import Theorems.hex_55.hex_39.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_incl_act
import Theorems.hex_72.hex_21.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_position_tprod
import Theorems.hex_31.hex_88.Thm_GlobalTheory_CompanionTheory_Ipf_Aut_Adj_sm_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ipf GlobalTheory.CompanionTheory.Ipf.Aut GlobalTheory.CompanionTheory.Ipf.Aut.Adj
variable {D : D7} {V W : HSp D} {S S' : D.what₂.Tau → SPar} {M : DSModel V S} {M' : DSModel W S'} {Z P : Type}
  [AddCommGroup P] [Module ℂ P] {θ : InfFam D} {ω : GA D V × GA D W →* Module.End ℂ (Z → ℂ)}
  {ω' : GA D W × GA D V →* Module.End ℂ (Z → ℂ)} {pt : P → Z → ℂ} {It : P →ₗ[ℂ] SmT M →ₗ[ℂ] SmT M'}
  {Tp : P → SmT M' →ₗ[ℂ] SmT M}
variable [DecidableEq D.what₂.Tau]
theorem solution (hω : ∀ g h, ω' (h, g) = ω (g, h)) (hI : GlobalTheory.Grid.IsIntw θ M' M ω' pt It) (hA : AdjRel It Tp)
    (τ : D.what₂.Tau) (h : Matrix (Fin W.rank) (Fin W.rank) ℂ) (hh : h ∈ Formalism.QuantumDeterminants.UH (gramAt D W τ)) (φ φ' : P)
    (v v' : SmT M') (hp : pt φ' = ω (1, atTau θ W τ h) (pt φ)) (hv : inclT M' v' = actT M' τ h (inclT M' v)) :
    Tp φ' v' = Tp φ v := by
  have hp' : pt φ' = ω' (atTau θ W τ h, 1) (pt φ) := by rw [hω]; exact hp
  have e : v' = intersection_update_fsHerm_neg_one M' τ (actS M' τ hh) v :=
    (GlobalTheory.Chain.RealIt.tensorLaw D W S' M').inj (hv.trans (incl_act M' τ hh v).symm)
  subst e
  clear hv
  induction v using PiTensorProduct.induction_on with
  | smul_tprod c w =>
    simp only [map_smul]
    congr 1
    rw [position_tprod]
    refine sm_ext M fun u => ?_
    rw [hA, hA, hI.eqK τ h hh φ φ' hp' (PiTensorProduct.tprod ℂ u), coe_update, actS_coe]
    exact congrArg _ (ell_act M' τ hh _ _)
  | add a b ha hb => simp only [map_add, ha, hb]
