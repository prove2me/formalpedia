-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.bkA_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:12:37.612128+00:00
-- url     : https://prove2.me/submissions/ccd20f20-6d92-4bb0-ad6c-f7801199fd08

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_ba.hex_06.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineMapLemmas
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_94.hex_49.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FontaineBoundsAllRecordsStatement
import Definitions.hex_c1.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_TateFilQuotAllRecordsStatement
import Definitions.hex_c7.hex_20.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_Adm8AllRecordsStatement
import Definitions.hex_c4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_FundamentalSequenceContinuityAllStatement
import Definitions.hex_36.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoDimensionRightExactStatement
import Definitions.hex_e0.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_BlochKatoCokernelOfDualityEulerStatement
import Definitions.hex_d9.hex_01.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsCochain
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Theorems.hex_53.hex_d5.Thm_PositivityTheory_LocalTateOrthogonality_Bk_B1_le_Z1f
import Theorems.hex_73.hex_ad.Thm_PositivityTheory_LocalTateOrthogonality_Orth_tdOrth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
noncomputable section
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution (D : D7) (h8 : LocalSituation.adm8 D) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (hL : DualL ((D.loc l).PD K))
    (hEu : ∀ (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O]
      [Algebra O LL], GoodO (Qp := ℚ_[l]) LL O →
      ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O) (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL),
        IsDual1 ((D.loc l).PD K) A.ρ A'.ρ P →
        finrank LL (H1V A.ρ) ≤
          finrank LL ↥(H0V A.ρ) + finrank LL ↥(H0V A'.ρ) + finrank ℚ_[l] ↥K.1 * finrank LL A.V)
    (hdim : LocalSituation.bkADim ((D.loc l).PD K)) : bkACore ((D.loc l).PD K) := by
  intro LL _ _ _ O _ _ hO A A' m hdR hm
  have ho := PositivityTheory.LocalTateOrthogonality.Orth.tdOrth D l K LL O hO A A' m hm hdR
  have hdR' := (h8 l K).1 LL O hO A A' m hdR hm
  have e1 := hdim LL O hO A hdR
  have e2 := hdim LL O hO A' hdR'
  have e3 := (h8 l K).2 LL O hO A A' m hdR hm
  have e4 := hEu LL O hO A A' m hm
  have e6 := hm.2.2.2
  unfold IsDR at hdR hdR'
  rw [← e6] at hdR'
  have hc : finrank LL (H1V A.ρ) ≤
      finrank LL (FiniteCohomology ((D.loc l).PD K) A.ρ) + finrank LL (FiniteCohomology ((D.loc l).PD K) A'.ρ) := by
    omega
  obtain ⟨h1, h2⟩ := hL LL O hO A A' m hm (finiteCocycles ((D.loc l).PD K) A.ρ) (finiteCocycles ((D.loc l).PD K) A'.ρ)
    (B1_le_Z1f _ A) (fun _ h => h.1) (B1_le_Z1f _ A') (fun _ h => h.1) ho hc
  exact ⟨fun a ha => ⟨ho a, h1 a ha⟩, fun b hb => ⟨fun h a ha => ho a ha b h, h2 b hb⟩⟩
end PositivityTheory.LocalTateOrthogonality.Bk
