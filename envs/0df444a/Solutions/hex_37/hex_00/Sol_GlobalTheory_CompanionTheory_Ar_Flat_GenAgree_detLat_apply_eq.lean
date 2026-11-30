-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenAgree.detLat_apply_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:15:32.645791+00:00
-- url     : https://prove2.me/submissions/bc282d8e-4944-4dbb-bdf3-54443de6ef6a

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge
import Definitions.hex_5a.hex_de.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExtFrameOfQuotientKernel
import Definitions.hex_b0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MatrixEqOfLinearIndependent
import Definitions.hex_a0.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdaptedSpan
import Definitions.hex_60.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigProjMemOfFree
import Definitions.hex_1c.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFrameInter
import Definitions.hex_2b.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeLatticeGenericAgree
import Theorems.hex_65.hex_75.Thm_GlobalTheory_CompanionTheory_Ggeo_FrameDet_det_eq_unit_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenAgree
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenAgree
theorem _root_.solution {F : Type} [AddCommGroup F] [Module Ω F] {Λ : Lat ξ F} {n : ℕ} {u : Fin n → F}
    (hu : LinearIndependent Ω u) {x : Cpt ξ} {A₀ : Matrix (Fin n) (Fin n) Ω}
    (h : Λ.IsFrameAt (fun i => ∑ j, A₀ i j • u j) x) :
    detLat Λ u x = Submodule.span (regAt ξ x) {A₀.det} := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨c, hc, -, -, e⟩ := GlobalTheory.CompanionTheory.Ggeo.FrameDet.det_eq_unit_mul Ω F (regAt ξ x) n u A₀ A hu h.1 hA.1 (h.2.symm.trans hA.2)
    rw [e]
    exact Submodule.mem_span_singleton.2 ⟨⟨c, hc⟩, rfl⟩
  · exact Submodule.span_mono (by rintro _ rfl; exact ⟨A₀, h, rfl⟩)
end GlobalTheory.CompanionTheory.Ar.Flat.GenAgree
