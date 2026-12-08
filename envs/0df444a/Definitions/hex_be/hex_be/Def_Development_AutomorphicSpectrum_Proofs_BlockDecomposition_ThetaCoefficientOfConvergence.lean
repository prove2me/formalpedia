-- Prove2me | Definitions.hex_be.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCoefficientOfConvergence
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCoefficientOfConvergence
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T04:18:51.323774+00:00
-- url     : https://prove2.me/theorems/bebe0dcb-722a-5dcb-b648-901696e81582
-- title:
--   Theta Coefficient Of Convergence
-- statement:
--   Definitions and structural lemmas for Theta Coefficient Of Convergence, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCoefficientOfConvergence.lean

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_56.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftInvSubtypeSum
import Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
import Definitions.hex_14.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfHermEBijective
import Definitions.hex_7a.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSumInvariantUnipotentTranslate
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_18.hex_1f.Thm_GlobalTheory_ThetaTransformMeas_countable_field
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
import Theorems.hex_68.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_descend
import Theorems.hex_37.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_descend
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Pointwise
namespace GlobalTheory.CompanionTheory.ThetaCoefND
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
variable {D : D7} {r : ℕ}
instance countable_hermE (D : D7) (r : ℕ) : Countable (HermE D r) := by
  haveI := GlobalTheory.ThetaTransformMeas.countable_field D.host.E
  haveI : Countable (Matrix (Fin r) (Fin r) D.host.E) :=
    inferInstanceAs (Countable (Fin r → Fin r → D.host.E))
  exact inferInstanceAs (Countable {b : Matrix (Fin r) (Fin r) D.host.E // _})
end GlobalTheory.CompanionTheory.ThetaCoefND
namespace GlobalTheory.CompanionTheory.ThetaCoefND
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND PositivityTheory.PfSWUS
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
variable {D : D7} {r : ℕ}
def fibreSum (V : HSp D) (φ : Mx D V.rank r → ℂ) (T : HermE D r) (h : GA D V) : ℂ :=
  ∑' x : {x : Matrix (Fin V.rank) (Fin r) D.host.E // gramQ V x = T.1}, φ (GlobalTheory.SiegelFormula.invPt V h x.1)
def fibreMean (V : HSp D) (ν : Measure (GA D V)) (φ : Mx D V.rank r → ℂ) (T : HermE D r) : ℂ :=
  ⨍ q, descend (GQ V) (fibreSum V φ T) q ∂autMeasure V ν
def gramOf (V : HSp D) (ξ : Matrix (Fin V.rank) (Fin r) D.host.E) : HermE D r :=
  ⟨gramQ V ξ, GlobalTheory.CompanionTheory.SplitGram.gramQ_herm V ξ⟩
def allEquiv (V : HSp D) (r : ℕ) :
    (Σ T : HermE D r, {x : Matrix (Fin V.rank) (Fin r) D.host.E // gramQ V x = T.1}) ≃
      Matrix (Fin V.rank) (Fin r) D.host.E where
  toFun p := p.2.1
  invFun x := ⟨gramOf V x, ⟨x, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨b, hb⟩, x, hg⟩
    change gramQ V x = b at hg
    subst hg
    rfl
  right_inv _ := rfl
end GlobalTheory.CompanionTheory.ThetaCoefND
end


