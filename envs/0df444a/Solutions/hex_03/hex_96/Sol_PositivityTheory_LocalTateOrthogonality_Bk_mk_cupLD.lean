-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.mk_cupLD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:41:20.681292+00:00
-- url     : https://prove2.me/submissions/46bcd4bd-ce44-4611-90bf-8a2ba88b049e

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
import Theorems.hex_8d.hex_ed.Thm_PositivityTheory_LocalTateOrthogonality_Bk_mk_liftD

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
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    {O : Type} [CommRing O] [Algebra O LL]
variable {PD}
variable {A A' : GRep G Qp LL O} {LA : Lattice (O := O) A.ρ} {LA' : Lattice (O := O) A'.ρ}
  {m : A.V →ₗ[LL] A'.V →ₗ[LL] LL} {L1 : Lattice (O := O) (charRep (cycLL PD LL))}
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem _root_.solution (hL1 : L1.T = LinearMap.range (Algebra.linearMap O LL))
    (hm : IsDualLat1 PD LA LA' m) (d : G → A.V) (hd : ∀ g, d g ∈ LA.T) (c : G → A'.V ⧸ LA'.T)
    (p : G × G) : (Submodule.Quotient.mk (cupLD LA' m d c p) : LL ⧸ L1.T) =
      pairD hL1 hm ⟨d p.1, hd _⟩ (actD LA' p.1 (c p.2)) := by
  conv_rhs => rw [← mk_liftD LA' (c p.2)]
  rfl
end PositivityTheory.LocalTateOrthogonality.Bk
