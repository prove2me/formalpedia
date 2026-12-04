-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.JmTh.thetaL_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:26.073313+00:00
-- url     : https://prove2.me/submissions/1c824cb3-fdcf-429d-ad15-f9d2afbd0480

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Mathlib
import Definitions.hex_96.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductTransposeInverseDualReverse
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocalLanglandsOfIrreducibleAdmissibleImports
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_ce.hex_fe.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_JacquetModuleThetaTwist
import Theorems.hex_15.hex_78.Thm_GlobalTheory_CompanionTheory_ThetaInv_thetaW_thetaW
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.CompanionTheory.ThetaProd
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR CompanionTheory.RgGu.NR.JmTh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.NR.JmTh
theorem _root_.solution {h : ℕ} (d : Fin h → ℕ) : Function.Surjective (thetaL (A := k) d) := by
  intro m
  let P := Equiv.piCongrLeft (fun b => GL (Fin (d b)) k) (Fin.revPerm : Equiv.Perm (Fin h))
  refine ⟨fun b => thetaW k (d b) (P m b), ?_⟩
  funext a
  show thetaW k _ (thetaW k _ (P m (Fin.revPerm a))) = m a
  rw [GlobalTheory.CompanionTheory.ThetaInv.thetaW_thetaW]
  exact Equiv.piCongrLeft_apply_apply (fun b => GL (Fin (d b)) k) Fin.revPerm m a
end CompanionTheory.RgGu.NR.JmTh
