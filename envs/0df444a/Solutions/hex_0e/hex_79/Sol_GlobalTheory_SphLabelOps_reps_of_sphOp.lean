-- Prove2me | solution 1 for GlobalTheory.SphLabelOps.reps_of_sphOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:23:40.675476+00:00
-- url     : https://prove2.me/submissions/aaf4d976-d607-4041-a8f9-dc7ea65ac23b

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
import Theorems.hex_b1.hex_b5.Thm_GlobalTheory_SphLabelOps_Reps_of_dc
import Theorems.hex_10.hex_17.Thm_GlobalTheory_SphLabelOps_exists_real_unif
import Theorems.hex_90.hex_ef.Thm_GlobalTheory_SphLabelOps_hyp_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_54.hex_d5.Thm_GlobalTheory_IdemSupport_supported_group_and_prime_idempotents
import Theorems.hex_34.hex_f2.Thm_GlobalTheory_InertDoubleCoset_inert_double_cosets
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_SplitLabel_split_label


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
theorem _root_.solution (hK : hyp V P = K) (h : IsPrimeIdem P e f) (h1 : ϖ ∈ P.asIdeal) (h2 : ϖ ∉ P.asIdeal ^ 2)
    (hg : SuppF V f g) (hD : DivAt V e (ϖ : D.host.E) d g) {R : Finset (GA D V)} (hR : SphOp V P d R) :
    Reps K g R := by
  obtain ⟨e', f', ϖ', α, -, h', h1', h2', hd, -, -, hα, hD', -, hc⟩ := hR
  obtain ⟨rfl, rfl⟩ := ((supported_group_and_prime_idempotents V).2.2.1 P e f h).2.2.2.1 e' f' h'
  have hK' := (hyp_eq h).symm.trans hK
  rw [hK'] at hc
  obtain ⟨a, ha, b, hb, rfl⟩ : ∃ a ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f' k},
      ∃ b ∈ {k | k ∈ KsphC V ∅ ∧ SuppF V f' k}, α = a * g * b := by
    rcases id h with ⟨hs, rfl⟩ | ⟨rfl, -⟩
    · exact GlobalTheory.SplitLabel.split_label V P e' ϖ ϖ' d g α hs h1 h2 h1' h2' hg hα hD hD'
    · obtain ⟨a, b, ha, ha', hb, hb', e⟩ :=
        (GlobalTheory.InertDoubleCoset.inert_double_cosets V P f' h (exists_real_unif D P) g hg).2.2 ϖ ϖ' d α h1 h2 h1' h2'
          hd hα hD hD'
      exact ⟨a, ⟨ha, ha'⟩, b, ⟨hb, hb'⟩, e⟩
  rw [hK'] at ha hb
  exact Reps.of_dc ha hb ⟨fun γ hγ => (hc.1 γ hγ).2, hc.2⟩
end GlobalTheory.SphLabelOps
