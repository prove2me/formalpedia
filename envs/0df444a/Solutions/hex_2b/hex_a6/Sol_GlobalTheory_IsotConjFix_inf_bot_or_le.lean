-- Prove2me | solution 1 for GlobalTheory.IsotConjFix.inf_bot_or_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:19:00.599131+00:00
-- url     : https://prove2.me/submissions/28ffe0bc-2f68-434e-9cd6-84ae8dff7081

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorIdentityIsotypicConjugateType
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.IsotConjFix
open Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]
namespace GlobalTheory.IsotConjFix
theorem _root_.solution {ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A} {σ : Formalism.L2.NG.FinTyp L n} {Φ : σ.S →ₗ[ℂ] A}
    (hΦ : IsEqvA ρ σ Φ) (W : Submodule ℂ A) (hW : ∀ h, ∀ y ∈ W, ρ h y ∈ W) :
    LinearMap.range Φ ⊓ W = ⊥ ∨ LinearMap.range Φ ≤ W := by
  let K : Submodule ℂ (Formalism.AUTREP.GAf L n → ℂ) := (W.comap Φ).map σ.S.subtype
  have hle : K ≤ σ.S := by
    rintro _ ⟨f, -, rfl⟩
    exact f.2
  have hst : ∀ h, ∀ f ∈ K, Formalism.L2.NG.rt L n h f ∈ K := by
    rintro h _ ⟨f, hf, rfl⟩
    refine ⟨⟨_, σ.stable h f f.2⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap] at hf ⊢
    rw [hΦ h f]
    exact hW h _ hf
  rcases σ.irr K hle hst with hK | hK
  · left
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_inf, LinearMap.mem_range] at hy
    obtain ⟨⟨f, rfl⟩, hy⟩ := hy
    have hm : (f : Formalism.AUTREP.GAf L n → ℂ) ∈ K := ⟨f, hy, rfl⟩
    rw [hK, Submodule.mem_bot] at hm
    have e : f = 0 := Subtype.ext hm
    rw [e, map_zero]
    exact Submodule.zero_mem _
  · right
    intro y hy
    rw [LinearMap.mem_range] at hy
    obtain ⟨f, rfl⟩ := hy
    have hm : (f : Formalism.AUTREP.GAf L n → ℂ) ∈ K := by rw [hK]; exact f.2
    obtain ⟨g, hg, hgf⟩ := hm
    have e : g = f := Subtype.ext hgf
    subst e
    exact hg
end GlobalTheory.IsotConjFix
