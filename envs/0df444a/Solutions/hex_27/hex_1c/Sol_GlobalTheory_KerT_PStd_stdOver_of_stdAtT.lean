-- Prove2me | solution 1 for GlobalTheory.KerT.PStd.stdOver_of_stdAtT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:19:27.872745+00:00
-- url     : https://prove2.me/submissions/9ace036b-9aed-4427-af35-4969f7d3400e

import Mathlib
import Definitions.hex_3b.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BelowFiniteNonempty
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_d1.hex_da.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SubstitutionAdjoint
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPDelAtrEqLocPNabAtr
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Definitions.hex_5f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryCarries
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationLeOneOfMemZmu
import Definitions.hex_f5.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubHalfRankInt
import Definitions.hex_77.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlaceOverPInducedByAlgebraicPadicEmbedding
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_71.hex_23.Def_Formalism_LocalToGlobal_Columns_AtTLemmas
import Definitions.hex_b1.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulEqOfUnif
import Theorems.hex_1b.hex_69.Thm_Formalism_L2_Col_Primes_Ok_piT_ne_zero
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_4b.hex_05.Thm_GlobalTheory_StdReps_localization_conj_le_of_le
import Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
import Theorems.hex_ac.hex_08.Thm_P2M_GlobalTheory_CharVal_conjP_conjP__30e8d6e9d4f6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.KerT
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.KerT GlobalTheory.KerT.PStd
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (WtCompat InDeg HAt LatWithBasis admitted InClosure extLat ptTable detFac)
open GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable (InIntClosure Induces adj suppP StdAtT)
open GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation (UnramOver StdOver)
namespace GlobalTheory.KerT.PStd
theorem _root_.solution {X : Fields} {Pr : Primes X} (hPr : Pr.Ok) (u : Pr.Word) {n : ℕ}
    {SG : Finset (HeightOneSpectrum (𝓞 X.E))} (d : DecoSet X.E n (Pr.vT u) SG) (h : StdAtT d.1) : StdOver (Pr.T u) d.1.N := by
  intro Q hQ
  rw [← hPr.piT_norm u] at hQ
  rcases Q.isPrime.mem_or_mem hQ with h1 | h1
  · exact h ⟨Q, (Formalism.L2.Col.mem_divs (hPr.piT_ne_zero u) Q).2 h1⟩
  · have h2 := h ⟨conjPrime₂ Q, (Formalism.L2.Col.mem_divs (hPr.piT_ne_zero u) _).2 h1⟩
    have h3 := GlobalTheory.StdReps.localization_conj_le_of_le d.2.lat.fg d.2.uni stdLat_unimodular h2.le
    have h4 := GlobalTheory.StdReps.localization_conj_le_of_le stdLat_lattice.fg stdLat_unimodular d.2.uni h2.ge
    rw [GlobalTheory.CharVal.conjP_conjP'] at h3 h4
    exact le_antisymm h4 h3
end GlobalTheory.KerT.PStd
