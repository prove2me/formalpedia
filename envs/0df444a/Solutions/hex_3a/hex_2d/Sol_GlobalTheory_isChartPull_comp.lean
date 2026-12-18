-- Prove2me | solution 1 for GlobalTheory.isChartPull_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:51:13.699504+00:00
-- url     : https://prove2.me/submissions/f1aea24b-f2c0-4e8f-b828-894a36986ff9

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_c0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubstLiftXPowFrob
import Definitions.hex_3e.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedPDivGroupChartOfIsConnStatement
import Definitions.hex_89.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinatesStatement
import Definitions.hex_be.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawOfIsLawOfStatement
import Definitions.hex_b9.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfAddFormalGroupLawEvalPointsStatement
import Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRigidifiedExtensionOfSeriesPairStatement
import Definitions.hex_05.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationOfSeriesPairsStatement
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfFormalGroupLawCoboundaryOneEqZeroStatement
import Definitions.hex_38.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalAtNilpotentXEqCoordinate
import Definitions.hex_31.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogReducesStatement
import Definitions.hex_97.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiLogarithmPullbackTeichmullerLift
import Definitions.hex_16.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstZero
import Definitions.hex_71.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapExists
import Definitions.hex_1b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReductionMap
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleFreeFiniteOfReduction
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffSubstOfZero
import Definitions.hex_76.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModNoPTorsion
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDual
import Definitions.hex_40.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCommFormalGroupLawMapStatement
import Definitions.hex_1d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesSemilinearPDivGroupHomChaStatement
import Definitions.hex_fb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearPDivGroupHomChartConstantCoeffSubstStatement
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupChartSemilinearHomIsFormalGrouStatement
import Definitions.hex_e9.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationNaturalSemilinearStatement
import Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFormalGroupLawQuasiLogarithmsStatement
import Definitions.hex_80.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConnectedDieudonneFunctorQuasiLogarithms
import Theorems.hex_6d.hex_ac.Thm_GlobalTheory_chartPull_exists
import Theorems.hex_a3.hex_13.Thm_GlobalTheory_chartPull_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory
theorem _root_.solution {k k' k'' : Type} [Field k] [CharP k p] [PerfectRing k p] [Field k'] [CharP k' p]
    [PerfectRing k' p] [Field k''] [CharP k'' p] [PerfectRing k'' p] {σ : k →+* k'} {τ : k' →+* k''}
    {υ : k →+* k''} {G : PDivGroup p k} {G' : PDivGroup p k'} {G'' : PDivGroup p k''} {d e e' : ℕ}
    (c : Chart G d) (c' : Chart G' e) (c'' : Chart G'' e')
    {μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k} {ν : Fin e → MvPowerSeries (Fin e ⊕ Fin e) k'}
    {κ : Fin e' → MvPowerSeries (Fin e' ⊕ Fin e') k''} (hμ : IsLaw μ) (hν : IsLaw ν) (hκ : IsLaw κ)
    (hc : c.IsLawOf μ) (hc'' : c''.IsLawOf κ)
    (s : SemiHom σ G' G) (t : SemiHom τ G'' G') (u : SemiHom υ G'' G)
    (hu : ∀ n a, u.app n a = t.app n (s.app n a))
    (ms : Mod p hμ → Mod p hν) (mt : Mod p hν → Mod p hκ)
    (hs : IsChartPull c c' hμ hν s ms) (ht : IsChartPull c' c'' hν hκ t mt) :
    IsChartPull c c'' hμ hκ u (fun x => mt (ms x)) := by
  obtain ⟨mu, hmu⟩ := chartPull_exists c c'' hμ hκ hc hc'' u
  have e : (mu : Mod p hμ → Mod p hκ) = fun x => mt (ms x) :=
    funext (chartPull_comp c c' c'' hμ hν hκ s t u hu ms mt mu hs ht hmu)
  rw [← e]
  exact hmu
end GlobalTheory
