-- Prove2me | solution 1 for GlobalTheory.TwistPull.char_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:56:52.698723+00:00
-- url     : https://prove2.me/submissions/583b0e61-eee4-4d71-9b55-1f61b38802c3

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
import Theorems.hex_96.hex_24.Thm_GlobalTheory_TwistPull_finite_range
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
variable [IsTopologicalGroup (G D.host.E Ω)] [CompactSpace (G D.host.E Ω)]
namespace GlobalTheory.TwistPull
theorem _root_.solution {A : Type} [CommGroup A] {φ : G D.host.E Ω →* A} (hφ : IsOpen (φ.ker : Set (G D.host.E Ω))) {l : ℕ}
    (hpow : ∀ σ, ∃ n : ℕ, φ σ ^ (l ^ n) = 1) (f : φ.range →* ℂˣ) :
    IsOpen ((f.comp φ.rangeRestrict).ker : Set (G D.host.E Ω)) ∧
      ∃ n : ℕ, ∀ σ, (f.comp φ.rangeRestrict) σ ^ (l ^ n) = 1 := by
  classical
  haveI := finite_range hφ
  haveI := Fintype.ofFinite φ.range
  refine ⟨Subgroup.isOpen_mono (H₁ := φ.ker) (fun g hg => ?_) hφ, ?_⟩
  · have : φ.rangeRestrict g = 1 := Subtype.ext (MonoidHom.mem_ker.1 hg)
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, this, map_one]
  · have hg : ∀ g : φ.range, ∃ n : ℕ, g ^ (l ^ n) = 1 := fun g => by
      obtain ⟨σ, hσ⟩ := g.2
      obtain ⟨n, hn⟩ := hpow σ
      exact ⟨n, Subtype.ext (by rw [SubmonoidClass.coe_pow, ← hσ, hn]; rfl)⟩
    choose n hn using hg
    refine ⟨Finset.univ.sup n, fun σ => ?_⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ (φ.rangeRestrict σ)))
    rw [MonoidHom.comp_apply, ← map_pow, hk, pow_add, pow_mul, hn, one_pow, map_one]
end GlobalTheory.TwistPull
