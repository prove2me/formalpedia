-- Prove2me | solution 1 for GlobalTheory.DefiniteVolume.coset_of_isom
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:08:14.976254+00:00
-- url     : https://prove2.me/submissions/44306dad-1d57-4fc1-8078-a2e8ddb44999

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeGaussianSumOfLengthEqTsumStabilizerCosets
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeVolumeUnitaryGroupEqStatement
import Definitions.hex_10.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryGaugeVolumeLeClassNumberDefinite
import Theorems.hex_2f.hex_af.Thm_GlobalTheory_PointEquivariance_equivariance
import Theorems.hex_59.hex_df.Thm_GlobalTheory_PointEquivariance_lamX_mul_eq_iff
import Theorems.hex_ed.hex_a6.Thm_GlobalTheory_StabCosets_cT_star
import Theorems.hex_17.hex_d2.Thm_GlobalTheory_StabCosets_exists_isImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.DefiniteVolume
variable (I : AutInst)
theorem solution {r : ℕ} (h : HasSig I r 0) (x y : I.GA)
    (e : Isom I.E I.n (latOf I h y) (latOf I h x)) :
    ∃ a ∈ I.GFset, x.2⁻¹ * (a * y).2 ∈ I.Kset := by
  obtain ⟨γ, h1, h2⟩ := e
  change (γ : Matrix (Fin I.n) (Fin I.n) I.E)ᴴ * I.J * γ = I.J at h1
  change ∀ z, (γ : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ z ∈ lamX I x ↔ z ∈ lamX I y at h2
  have hγ : γ ∈ Formalism.UG.UJ (starRingEnd I.E) I.J := by
    show Formalism.UG.cT (starRingEnd I.E) (γ : Matrix (Fin I.n) (Fin I.n) I.E) * I.J * γ = I.J
    rw [GlobalTheory.StabCosets.cT_star]
    exact h1
  obtain ⟨a, ha1, ha2⟩ := GlobalTheory.StabCosets.exists_isImage I γ hγ
  refine ⟨a, ⟨γ, hγ, ha1, ha2⟩, ?_⟩
  have hl : lamX I (a * y) = lamX I x := by
    rw [(GlobalTheory.PointEquivariance.equivariance I y γ a hγ ha1 ha2).1]
    ext z
    simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, Matrix.toLin'_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (h2 u).2 hu
    · intro hz
      refine ⟨((γ⁻¹ : GL (Fin I.n) I.E) : Matrix (Fin I.n) (Fin I.n) I.E) *ᵥ z, (h2 _).1 ?_, ?_⟩
      · rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
        exact hz
      · rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  exact (GlobalTheory.PointEquivariance.lamX_mul_eq_iff I x (x⁻¹ * (a * y))).2 (by rw [mul_inv_cancel_left]; exact hl)
