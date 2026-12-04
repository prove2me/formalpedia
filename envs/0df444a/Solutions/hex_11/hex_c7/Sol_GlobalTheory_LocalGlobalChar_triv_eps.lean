-- Prove2me | solution 1 for GlobalTheory.LocalGlobalChar.triv_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:56.858481+00:00
-- url     : https://prove2.me/submissions/0da8b81f-78d9-4e4a-a2e5-935979dc304e

import Mathlib
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_e8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicCharacterTrivialOfLocal
import Theorems.hex_4b.hex_2b.Thm_GlobalTheory_LocalGlobalChar_pl_mul_self
import Theorems.hex_25.hex_bd.Thm_GlobalTheory_LocalGlobalChar_eps_cons
import Theorems.hex_4b.hex_98.Thm_GlobalTheory_LocalGlobalChar_mem_GinfC
import Theorems.hex_4e.hex_60.Thm_GlobalTheory_LocalGlobalChar_alg_idem
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_da.hex_db.Thm_GlobalTheory_IdemSupport_cA_algebraMap
import Theorems.hex_95.hex_f0.Thm_GlobalTheory_IdemSupport_exists_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.WeilParts
open scoped TensorProduct Kronecker ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalGlobalChar
open Filter Topology GlobalTheory.IdemSupport
variable {D : D7}
namespace GlobalTheory.LocalGlobalChar
theorem _root_.solution (V : HSp D) (ν : GA D V →* Circle) (hinf : ∀ g ∈ GinfC V, ν g = 1)
    (hpl : ∀ v g, SuppPl (pairA D.host.F 0 (ind {v})) V g → ν g = 1) (S : Finset (HeightOneSpectrum (𝓞 D.host.F))) :
    ∀ g, SuppPl (eps S) V g → ν g = 1 := by
  induction S using Finset.cons_induction with
  | empty => exact fun g hg => hinf g (mem_GinfC V hg)
  | cons v S hv ih =>
    intro g hg
    obtain ⟨h1, h2⟩ := eps_cons S v hv
    have h1' := congrArg (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D)) h1
    have h2' := congrArg (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D)) h2
    rw [map_mul] at h1' h2'
    rw [map_sub, map_one] at h2'
    obtain ⟨g₁, g₂, s₁, s₂, e⟩ := exists_split V (alg_idem (pl_mul_self v)) (cA_algebraMap _) g
    have t₁ : g₁ ∈ suppGroup V (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) (eps (S.cons v hv))) := fun i j => by
      rw [← s₁ i j, ← mul_assoc, h1']
    have t : g ∈ suppGroup V (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) (eps (S.cons v hv))) := hg
    have t₂ : g₂ ∈ suppGroup V (algebraMap (AF D.host.F) (Formalism.L2.Theta.AE D) (eps (S.cons v hv))) := by
      have := mul_mem (inv_mem t₁) t
      rwa [e, inv_mul_cancel_left] at this
    have u₂ : SuppPl (eps S) V g₂ := fun i j => by
      rw [← h2', mul_assoc, s₂ i j, t₂ i j]
    rw [e, map_mul, hpl v g₁ s₁, ih g₂ u₂, mul_one]
end GlobalTheory.LocalGlobalChar
