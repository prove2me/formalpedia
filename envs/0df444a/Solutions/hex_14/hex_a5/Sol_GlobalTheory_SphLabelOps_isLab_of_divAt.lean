-- Prove2me | solution 1 for GlobalTheory.SphLabelOps.isLab_of_divAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:46:16.686806+00:00
-- url     : https://prove2.me/submissions/2f1fb184-322c-43a1-a66a-8ca795f21071

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletedLatticeBasisAtPrime
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisor
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Theorems.hex_10.hex_17.Thm_GlobalTheory_SphLabelOps_exists_real_unif
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_34.hex_f2.Thm_GlobalTheory_InertDoubleCoset_inert_double_cosets
import Theorems.hex_4c.hex_60.Thm_GlobalTheory_SplitPlace_split_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphLabelOps
open Formalism.L2.NTheta GlobalTheory.IdemSupport
variable {D : D7} {V : HSp D} {P : HeightOneSpectrum (𝓞 D.host.E)} {e f : Formalism.L2.Theta.AE D}
variable {K : Subgroup (GA D V)} {ϖ : 𝓞 D.host.E} {d : List ℤ} {g : GA D V}
namespace GlobalTheory.SphLabelOps
theorem _root_.solution (h : IsPrimeIdem P e f) (h1 : ϖ ∈ P.asIdeal) (h2 : ϖ ∉ P.asIdeal ^ 2)
    (hd : d.Pairwise fun a b => b ≤ a) (hg : SuppF V f g) (hD : DivAt V e (ϖ : D.host.E) d g) : IsLab V P d := by
  obtain ⟨R, r1, r2⟩ : ∃ R : Finset (GA D V), (∀ γ ∈ R, SuppF V f γ) ∧
      IsCosetRep V {k | k ∈ KsphC V ∅ ∧ SuppF V f k} g R := by
    rcases id h with ⟨hs, rfl⟩ | ⟨rfl, -⟩
    · exact (GlobalTheory.SplitPlace.split_local V P e hs).2.1 g hg
    · exact (GlobalTheory.InertDoubleCoset.inert_double_cosets V P f h (exists_real_unif D P) g hg).2.1
  exact ⟨R, e, f, ϖ, g, fun v hv => absurd hv (Finset.notMem_empty v), h, h1, h2, hd, fun _ _ => Iff.rfl,
    fun _ _ _ => rfl, hg, hD, r1, r2⟩
end GlobalTheory.SphLabelOps
