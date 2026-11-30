-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Conj.Fam.transH_mem_stdH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:01:40.735129+00:00
-- url     : https://prove2.me/submissions/3b89fa82-7778-4672-94db-f0afd4e56045

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_50.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeDegreeNeg
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulP
import Definitions.hex_4b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalGroupActionRingHomStatement
import Definitions.hex_f3.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalHermitianActionPairingStatement
import Definitions.hex_84.hex_88.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaAdjointExactStatement
import Definitions.hex_1a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaEquivariantFrobeniusStatement
import Definitions.hex_28.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_BetaEquivariantFrobeniusStatement
import Definitions.hex_9d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalDataBaseChangeStatement
import Definitions.hex_d1.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FormalIsomorphismTransportStatement
import Definitions.hex_35.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlphaBetaIsomorphismTransportStatement
import Definitions.hex_c0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocalMatrixCoprimeDecompositionStatement
import Definitions.hex_57.hex_02.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FamilyGivesConjugateLieData
import Theorems.hex_0d.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Conj_Fam_mem_stdH
import Theorems.hex_38.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Conj_transH_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Conj.Fam
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {K : Type} [Field K] (C : ACurve K) {d : ℕ}
local notation "VV" K:max d:max => ((Fin d → K) × (Fin d → K))
namespace GlobalTheory.CompanionTheory.Ar.Conj.Fam
theorem _root_.solution {i : C.I} {φ ψ : Pt K 1 d} {lam : PS K 2 d}
    (hg : IntM C i (lin φ 1)) (hg' : IntM C i (lin ψ 1)) (hl : IntM C i (bil lam 1 1))
    {w : VV K d} (hw : w ∈ stdH C d i) : transH φ ψ lam w ∈ stdH C d i := by
  rw [mem_stdH] at hw ⊢
  rw [transH_apply]
  exact ⟨mulVec_mem_trivLat C hg hw.1, mulVec_mem_trivLat C (fun a b => hg' b a)
    (add_mem hw.2 (mulVec_mem_trivLat C (fun a b => hl b a) hw.1))⟩
end GlobalTheory.CompanionTheory.Ar.Conj.Fam
