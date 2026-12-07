-- Prove2me | solution 1 for GlobalTheory.TwistPull.exists_res_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:58:33.407194+00:00
-- url     : https://prove2.me/submissions/3f0519df-2980-486e-9009-0507bf21c085

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsResOfTameAt
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharUnramifiedOutsideOfLPowerGaloisCharStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinPullbackIsGoodTwistOfAnticyclotomicTame
import Theorems.hex_d1.hex_43.Thm_GlobalTheory_TwistPull_exists_chrEq_pull
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_e8.hex_70.Thm_GlobalTheory_ConjTwist_eq_res_of_chrEq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_42.hex_84.Thm_GlobalTheory_ToricDistribution_levelLe_one_of_pow
import Theorems.hex_1d.hex_30.Thm_GlobalTheory_exists_isRes_of_tameAt
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open GlobalTheory GlobalTheory.TwistPull
variable {D : D7} {Ω : Type} [Field Ω] [Algebra D.host.E Ω]
namespace GlobalTheory.TwistPull
theorem _root_.solution {a : Recip D Ω} (ha : a.Good) {r : G D.host.E Ω →* ℂˣ}
    (hr : IsOpen (r.ker : Set (G D.host.E Ω))) {l n : ℕ} (hl : l.Prime) (hp : ∀ σ, r σ ^ (l ^ n) = 1)
    {PP : Pl D.host.E} (hPP : Formalism.L2.NTheta.IsIdemAt (idemAt PP) PP) (hlP : ((l : ℕ) : 𝓞 D.host.E) ∉ PP.asIdeal) :
    ∃ ρ : (kP PP)ˣ →* ℂˣ, ∀ x : (AE D)ˣ, (1 - idemAt PP) * (x : AE D) = 1 - idemAt PP →
      ∀ (hi : toEAf D (x : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E) (u : (kP PP)ˣ),
        resS D.host.F PP ⟨_, hi⟩ = u → a.pull r x = ρ u := by
  obtain ⟨c, χ, hc, hχ, hcr⟩ := exists_chrEq_pull ha hr (pow_ne_zero n hl.ne_zero) hp
  have ht : χ.TameAt PP := GlobalTheory.ToricDistribution.levelLe_one_of_pow hl (hχ.pow hp) hlP
  obtain ⟨ρ, hρ⟩ := GlobalTheory.exists_isRes_of_tameAt D χ PP ht
  exact ⟨ρ, fun x hx hi u hu =>
    Units.ext ((hcr x).symm.trans (GlobalTheory.ConjTwist.eq_res_of_chrEq hc hPP ht hρ x hx hi u hu))⟩
end GlobalTheory.TwistPull
