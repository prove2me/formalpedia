-- Prove2me | solution 1 for GlobalTheory.TypeConstLoc.map_redK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T16:20:15.72677+00:00
-- url     : https://prove2.me/submissions/97177d6f-04cb-46b4-a611-8eff3d66ffa3

import Mathlib
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_2b.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypeFunctionConstantTermVanishSplitPlace
import Theorems.hex_4e.hex_e3.Thm_GlobalTheory_TypeConstLoc_resEquiv_residue
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_74.hex_22.Thm_GlobalTheory_AdelicU_coe_stabLocEquiv
import Theorems.hex_75.hex_90.Thm_GlobalTheory_AdelicU_splitRed_val
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Cusp GlobalTheory.SplitWeil
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalNoFixedVectors (radical)
noncomputable section
open GlobalTheory GlobalTheory.TypeConstLoc
open GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.StandardMaximalParabolic ValuativeRel
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {L : Submodule (𝓞 E) (Fin n → E)} {v} (s : SplitAt σ J L v)
namespace GlobalTheory.TypeConstLoc
theorem _root_.solution (x : GLoc σ J v) (hx : x ∈ stabLoc σ J L v) (hK) :
    letI := GlobalTheory.LocalData.complRel v
    haveI := GlobalTheory.LocalData.isLocalField v
    Matrix.GeneralLinearGroup.map (resEquiv v).toRingHom (GlobalTheory.LocGL.redK (Fv F v) (Fin n) ⟨s.equiv x, hK⟩) =
      s.red ⟨x, hx⟩ := by
  letI := GlobalTheory.LocalData.complRel v
  haveI := GlobalTheory.LocalData.isLocalField v
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, GlobalTheory.LocGL.redK_apply]
  change resEquiv v _ = ((splitRed s.cm s.herm s.selfDual s.isBasis ⟨x, hx⟩ : GL (Fin n) (ResF v)) :
    Matrix (Fin n) (Fin n) (ResF v)) i j
  have hc := coe_stabLocEquiv s.cm s.herm s.selfDual s.isBasis ⟨x, hx⟩ i j
  have hmem : ((s.equiv x : GL (Fin n) (Fv F v)) : Matrix (Fin n) (Fin n) (Fv F v)) i j ∈
      v.adicCompletionIntegers F := by
    change ((splitEquivIn s.cm s.herm s.emb s.basis x : GL (Fin n) (Fv F v)) : Matrix (Fin n) (Fin n) (Fv F v)) i j ∈ _
    rw [← hc]
    exact ((stabLocEquiv s.cm s.herm s.selfDual s.isBasis ⟨x, hx⟩).1 i j).2
  rw [splitRed_val, Matrix.map_apply, resEquiv_residue _ _ _ hmem]
  congr 1
  exact Subtype.ext hc.symm
end GlobalTheory.TypeConstLoc
