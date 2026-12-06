-- Prove2me | solution 1 for GlobalTheory.TwistPull.isOpen_ker_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:37:35.334912+00:00
-- url     : https://prove2.me/submissions/f1c88f2f-6191-4b4f-8c47-61b9a04871d8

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
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution {a : Recip D Ω} (ha : a.Good) {A : Type} [CommGroup A] {φ : G D.host.E Ω →* A}
    (h : IsOpen (φ.ker : Set (G D.host.E Ω))) : IsOpen ((a.pull φ).ker : Set (AE D)ˣ) := by
  have e : ((descend φ).ker : Set (Gab D.host.E Ω)) = (toAb D.host.E Ω) '' (φ.ker : Set (G D.host.E Ω)) := by
    ext g
    constructor
    · intro hg
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective _ g
      refine ⟨σ, ?_, rfl⟩
      have h1 : descend φ (toAb D.host.E Ω σ) = 1 := hg
      rw [descend_toAb h] at h1
      exact h1
    · rintro ⟨σ, hσ, rfl⟩
      show descend φ (toAb D.host.E Ω σ) = 1
      rw [descend_toAb h]
      exact hσ
  have ho : IsOpen ((descend φ).ker : Set (Gab D.host.E Ω)) := by
    rw [e]
    exact QuotientGroup.isOpenMap_coe _ h
  have hc : Continuous (a.sym) := ha.artin.quot.continuous.comp (Continuous.units_map _ ha.cont)
  exact ho.preimage hc
end GlobalTheory.TwistPull
