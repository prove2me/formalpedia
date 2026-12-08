-- Prove2me | solution 1 for GlobalTheory.EqCovol.SameSpace.mem_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T02:23:54.742498+00:00
-- url     : https://prove2.me/submissions/0bf0d064-a209-4ad8-9081-5d23a6971a2b

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f3.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualTr
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsAdelicMatrix
import Definitions.hex_c5.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StrongApproximation
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_e4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjIsometryFlagDomainGroupNeZero
import Definitions.hex_e1.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalSetConjFiniteIndexSubgroup
import Definitions.hex_61.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexComapPairOfDenseImage
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicIndefiniteSelfDualTraceFormStatement
import Definitions.hex_fd.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFullLevelGroupIffCongruenceLcmStatement
import Definitions.hex_4e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceDetEqOneOfThreeLeStatement
import Definitions.hex_ac.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagDomainDataOfFiniteIndexSubgroupStatement
import Definitions.hex_4e.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexConjEqOfPowEqStatement
import Definitions.hex_8e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumeEqSelfDualLatticesSameHermitianSpace
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_f8.hex_c4.Thm_GlobalTheory_MatchTerm_Cl_cong


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UTrans GlobalTheory.UTrans.StrongApprox GlobalTheory.AdLat
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.EqCovol GlobalTheory.EqCovol.SameSpace
variable {R : Type} [CommRing R] {n : ℕ} {σ : R →+* R} {G : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.EqCovol.SameSpace
theorem _root_.solution {H : AddSubgroup (Fin n → R)} {M : ℕ} {k : GL (Fin n) R} : k ∈ cong σ G H M ↔
    IsU σ G k.1 ∧ k.1.det = 1 ∧ (k⁻¹).1 ∈ stab H ∧ ∃ B ∈ stab H, k.1 = 1 + (M : R) • B := Iff.rfl
end GlobalTheory.EqCovol.SameSpace
