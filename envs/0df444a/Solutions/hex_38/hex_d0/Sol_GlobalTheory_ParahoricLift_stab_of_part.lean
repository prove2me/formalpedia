-- Prove2me | solution 1 for GlobalTheory.ParahoricLift.stab_of_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:26:27.00148+00:00
-- url     : https://prove2.me/submissions/e85e0f43-af17-48cd-8d50-12e27206051f

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a5.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicUnitarySplitPlaceComponent
import Definitions.hex_bd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHyperspecialOfSplitPlaceStabilizer
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_8d.hex_1c.Thm_GlobalTheory_SplitStab_stab_of_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ParahoricLift
variable {A : Type} [CommRing A] {n : ℕ}
namespace GlobalTheory.ParahoricLift
theorem _root_.solution {S : Subring A} (σ : A →+* A) (J : Matrix (Fin n) (Fin n) A) (H : Submodule S (Fin n → A))
    (hH : ∀ y, y ∈ H ↔ ∀ z ∈ H, Formalism.UG.hform σ J z y ∈ S) {p : A} (hp : p ∈ S) (hq : σ p ∈ S) (g : GL (Fin n) A)
    (hg : Formalism.UG.cT σ g.1 * J * g.1 = J) (hs : (p + σ p) • (g.1 - 1) = g.1 - 1) (m m' : Matrix (Fin n) (Fin n) A)
    (hm : ∀ y ∈ H, m *ᵥ y ∈ H) (hm' : ∀ y ∈ H, m' *ᵥ y ∈ H) (hmm : p • (m * m') = p • (1 : Matrix (Fin n) (Fin n) A))
    (hgm : p • g.1 = p • m) : (∀ y ∈ H, g.1 *ᵥ y ∈ H) ∧ ∀ y ∈ H, (g⁻¹).1 *ᵥ y ∈ H := by
  have e : ∀ y, p • g.1 *ᵥ y = p • m *ᵥ y := fun y => by
    rw [← Matrix.smul_mulVec, hgm, Matrix.smul_mulVec]
  have key := GlobalTheory.SplitStab.stab_of_half σ J S.toAddSubgroup H.toAddSubgroup hH (p := p)
    (fun y hy => H.smul_mem ⟨p, hp⟩ hy) (fun y hy => H.smul_mem ⟨σ p, hq⟩ hy) hg
    (fun i j => congrFun (congrFun hs i) j)
    (fun y hy => by
      show p • g.1 *ᵥ y ∈ H
      rw [e]; exact H.smul_mem ⟨p, hp⟩ (hm y hy))
    (fun y hy => ⟨m' *ᵥ y, hm' y hy, by
      show p • y = p • g.1 *ᵥ (m' *ᵥ y)
      rw [e, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, hmm, Matrix.smul_mulVec, Matrix.one_mulVec]⟩)
  refine ⟨fun y hy => (key y).1 hy, fun y hy => (key _).2 ?_⟩
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  exact hy
end GlobalTheory.ParahoricLift
