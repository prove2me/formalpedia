-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Prs.Dat.rest
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:59:03.079095+00:00
-- url     : https://prove2.me/submissions/a076d41e-86ee-45b9-a3c6-64dfa188b4bb

import Theorems.hex_59.hex_a8.Thm_GlobalTheory_ThK_Dbl_Prs_Dat_sch
import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_3f.hex_8a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsD
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_d7.hex_2d.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsL
import Theorems.hex_34.hex_b7.Thm_GlobalTheory_ThK_Dbl_Prs_finPart_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Prs
open scoped TensorProduct Classical
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dens
open PositivityTheory.ThKF (ArchOp PureAct)
open PositivityTheory.ThK (LocRepEx)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' n d : ℕ}
  {Y : Spc F E n} {W : Spc F E d} {B : Base F E} {M : Model σ Y W} {o : Rep σ Y W} {R : RealMaps F a a'} {Rf : FinMaps F a a'}
  {p : SInf F (Fin n × Fin d) →ₗ[ℂ] R.Pi} {q : ∀ v, ((Fin n × Fin d → Fv F v) → ℂ) →ₗ[ℂ] Rf.Pi v} {T T₁ : Finset (Pl F)}
theorem solution (hM : M.IsGood B.ψ) {f φ} (h : Dat B M T f φ) : Rest (evI F) f (finPart φ) := by
  exact ⟨finPart_add φ, GlobalTheory.ThK.Dbl.Prs.Dat.sch hM h⟩
