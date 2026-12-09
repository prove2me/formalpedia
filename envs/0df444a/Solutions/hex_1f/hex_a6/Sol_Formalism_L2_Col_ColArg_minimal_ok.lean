-- Prove2me | solution 1 for Formalism.L2.Col.ColArg.minimal_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T00:03:47.124493+00:00
-- url     : https://prove2.me/submissions/f84af893-8394-4494-b81a-16c663ee588c

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
import Theorems.hex_d5.hex_f4.Thm_Formalism_L2_Col_dsigC_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
variable {W Ch} (hX : X.Ok) (A : ColArg W Ch)
namespace Formalism.L2.Col
namespace ColArg
theorem _root_.solution (hW : W.Ok) (num : ScNum) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) (Sq : Set ℕ) :
    ColArgOk W Ch (ColArg.minimal W Ch num sel Sq) where
  np_lat u w hw := absurd hw (Finset.notMem_empty _)
  supp_served w h := absurd h (Finset.notMem_empty _)
  served_alt u := Finset.notMem_empty _
  supp_alt u w h := by
    classical
    show w ∈ Finset.univ.biUnion fun u => (finite_prW (K := X.K) (Pr.T u)).toFinset
    exact Finset.mem_biUnion.2 ⟨u, Finset.mem_univ u, (Set.Finite.mem_toFinset _).2 h⟩
  supp_sat w hw w' h := by
    classical
    change w ∈ Finset.univ.biUnion (fun u => (finite_prW (K := X.K) (Pr.T u)).toFinset) at hw
    show w' ∈ Finset.univ.biUnion fun u => (finite_prW (K := X.K) (Pr.T u)).toFinset
    obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hw
    have hu' : prW w = Pr.T u := (Set.Finite.mem_toFinset (finite_prW (K := X.K) (Pr.T u))).1 hu
    exact Finset.mem_biUnion.2 ⟨u, Finset.mem_univ u, (Set.Finite.mem_toFinset _).2 (h.trans hu')⟩
  dsig_pos τ := dsigC_pos W hW τ
end ColArg
end Formalism.L2.Col
