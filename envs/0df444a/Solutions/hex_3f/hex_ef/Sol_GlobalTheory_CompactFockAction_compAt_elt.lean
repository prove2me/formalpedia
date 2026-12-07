-- Prove2me | solution 1 for GlobalTheory.CompactFockAction.compAt_elt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:23.506596+00:00
-- url     : https://prove2.me/submissions/f8018916-0465-4eea-ac39-c025c1da476a

import Mathlib
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_86.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumRealPlacesFockVacuumCharacterStatement
import Definitions.hex_97.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumCharacterPositiveDefiniteSource
import Definitions.hex_9c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorMaximalCompactBasisSubstitut
import Definitions.hex_8f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorChangeOrthonormalBasesSubst
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_f9.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactSubgroupsActOnFockVectorsAllSignatures
import Theorems.hex_52.hex_56.Thm_GlobalTheory_CompactFockAction_inv_mul_fr
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_CompactFockAction_unfr_mem
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.WeilParts GlobalTheory.VacuumCharacter
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompactFockAction
variable {D : D7}
variable {V : HSp D} (A : Fr V) (τ : D.what₂.Tau)
variable {τ} {h : Matrix (Fin V.rank) (Fin V.rank) ℂ}
namespace GlobalTheory.CompactFockAction
theorem _root_.solution {θ : InfFam D} (hθ : IsInfFam θ) (hh : h ∈ Formalism.REAL.Kset (A.ε τ)) (ρ : D.what₂.Tau) :
    compAt θ ρ (Formalism.L2.Theta.mt V (A.elt θ τ h)) = (A.fr ρ)⁻¹ * atPl τ h ρ * A.fr ρ := by
  have hs := GlobalTheory.PointAtPlaceHom.atTau_spec hθ V τ (unfr_mem A hh)
  unfold atPl
  split_ifs with e
  · rw [e]; exact hs.2.1
  · rw [Matrix.mul_one, inv_mul_fr]; exact hs.2.2 ρ e
end GlobalTheory.CompactFockAction
