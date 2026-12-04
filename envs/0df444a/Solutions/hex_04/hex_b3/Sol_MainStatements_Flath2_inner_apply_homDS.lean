-- Prove2me | solution 1 for MainStatements.Flath2.inner_apply_homDS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:40:41.155112+00:00
-- url     : https://prove2.me/submissions/0eff8fe8-3d38-43a5-b892-346af8ec102d

import Definitions.hex_99.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwise
import Definitions.hex_53.hex_7f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_IrredSt
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_FlatHermitianReps_AdmissibleRepresentationFactorisation
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_8e.hex_db.Thm_GlobalTheory_AutMult_inner_eq_bePi
import Theorems.hex_d2.hex_cc.Thm_GlobalTheory_AutMult_isIrrUnitary_dsRep
import Theorems.hex_aa.hex_df.Thm_GlobalTheory_AutMult_toInf_mul_toFin
import Theorems.hex_95.hex_de.Thm_GlobalTheory_TrAct_toInf_apply_homDS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.PRep (IsAdmissible)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped InnerProductSpace
open MainStatements MainStatements.Flath2
open GlobalTheory.PRep (fixed smoothPart smoothRep IsSmooth)
open scoped Topology
set_option maxHeartbeats 400000
namespace MainStatements.Flath2
theorem _root_.solution {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} {M : DSModel V S} {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {π : GA D V →* (H →L[ℂ] H)}
    (hπ : IsUnitaryRep π) {K : Subgroup (GfC V)} {Φ : ContinuousMultilinearMap ℂ M.H H} (hΦ : Φ ∈ homDS M π ⊤)
    (hfix : ∀ k ∈ K, ∀ y, π (k : GA D V) (Φ y) = Φ y) (g : GA D V) (hg : toFin V g ∈ K) :
    ⟪Φ (fun τ => unitVec (M.H τ)), π g (Φ (fun τ => unitVec (M.H τ)))⟫_ℂ =
      ⟪Φ (fun τ => unitVec (M.H τ)), Φ (fun τ => unitVec (M.H τ))⟫_ℂ * phiDS M g := by
  classical
  have e1 : π g (Φ (fun τ => unitVec (M.H τ))) =
      π (toInf V g : GA D V) (π (toFin V g : GA D V) (Φ (fun τ => unitVec (M.H τ)))) := by
    conv_lhs => rw [← toInf_mul_toFin g]
    rw [map_mul]; rfl
  rw [e1, hfix _ hg, GlobalTheory.TrAct.toInf_apply_homDS D V S M H π ⊤ Φ hΦ g]
  rw [inner_eq_bePi (fun τ => isIrrUnitary_dsRep M τ) hπ hΦ hΦ]
  rfl
end MainStatements.Flath2
