-- Prove2me | solution 1 for GlobalTheory.AscFin.DualParts.pcFB_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:33:08.641587+00:00
-- url     : https://prove2.me/submissions/05df8f89-6e10-471c-8ae7-1e5006ef4ce5

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapPreservesVacuumProof
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridLatticesCompactSelfDualSplittingStatement
import Definitions.hex_26.hex_b7.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_CharLem
import Definitions.hex_fd.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiToBesselPiecesMutualAnnihilators
import Theorems.hex_84.hex_f4.Thm_GlobalTheory_AscFin_DualParts_mulVec_latV_idLat
import Theorems.hex_3f.hex_66.Thm_GlobalTheory_AscFin_DualParts_projX_mem
import Theorems.hex_b5.hex_14.Thm_GlobalTheory_AscFin_DualParts_projY_mem
import Theorems.hex_4e.hex_33.Thm_GlobalTheory_AscFin_DualParts_witt_projCore_mem_split_lattice_completion
import Theorems.hex_7f.hex_ec.Thm_GlobalTheory_AscFin_DualParts_dual_parts
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9d.hex_89.Thm_GlobalTheory_ChiGrid_GridData_isV
import Theorems.hex_01.hex_2e.Thm_GlobalTheory_FinPl_FlatVacuum_mulVec_latV_of_local
import Theorems.hex_20.hex_0a.Thm_GlobalTheory_GlEmbed_hY
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_0c.hex_d7.Thm_GlobalTheory_T_grid_lattices_compact_selfDual_splitting
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.DualParts
open GlobalTheory.MixModel.HypDec
variable {D : D7}
namespace GlobalTheory.AscFin.DualParts
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} W F => ∀ σ (h : 2 * (σ + 1) + 2 ≤ D.R.m) (h' : 2 * σ + 2 ≤ D.R.m),
    (∀ ξ, MxAt (fun _ => True) ξ → (ξ ∈ (pcFB W F σ h h').B₁ ↔ ∀ η ∈ (pcFB W F σ h h').B₂,
      W.ψ (symplO _ _ ((F.dB σ h').incX _ ξ) ((F.dB σ h').incY _ η)) = 1)) ∧
    (∀ η, MxAt (fun _ => True) η → (η ∈ (pcFB W F σ h h').B₂ ↔ ∀ ξ ∈ (pcFB W F σ h h').B₁,
      W.ψ (symplO _ _ ((F.dB σ h').incX _ ξ) ((F.dB σ h').incY _ η)) = 1)) := by
  intro D hD T L μ0 hL sc G W M hM F hF σ h h'
  have HI := GlobalTheory.T.grid_lattices_compact_selfDual_splitting D hD T L μ0 hL sc G W M hM F hF
  have hWsd : IsSelfDualC (G.V (.grid (2 * σ + 2) 0)) (idLat (shiftId G) (G.Λ (.grid (2 * σ + 2) 0))) :=
    (HI.1 (2 * σ + 2) (by omega)).2.2.2
  have hVsd : IsSelfDualC (G.V (.grid (2 * σ + 2 + 1) 0)) (G.Λ (.grid (2 * σ + 2 + 1) 0)) :=
    (G.isV (X := .grid (2 * σ + 2 + 1) 0) ⟨by omega, by omega⟩
      (fun j hj => by have := (Node.grid.inj hj).1; omega)).sd
  have hΛ : Submodule.IsLattice D.host.E (G.Λ (.grid (2 * σ + 2) 0)) :=
    (G.isV (X := .grid (2 * σ + 2) 0) ⟨by omega, by omega⟩
      (fun j hj => by have := (Node.grid.inj hj).1; omega)).sd.1
  have monoV := fun v => ((HI.2.1 (σ + 1) h).2.1 v).2
  have monoW := fun v => ((HI.2.1 σ h').2.1 v).1
  have h0 : ∀ y ∈ latV _ (G.Λ (.grid (2 * σ + 2 + 1) 0)) (fun _ => True),
      ((F.dJ (σ + 1) h).j0 * (F.dJ (σ + 1) h).p0) *ᵥ y ∈ latV _ (G.Λ (.grid (2 * σ + 2 + 1) 0)) (fun _ => True) :=
    fun y hy => GlobalTheory.FinPl.FlatVacuum.mulVec_latV_of_local hVsd.1 hVsd.1 _ (fun v _ z hz => witt_projCore_mem_split_lattice_completion (monoV v) hz) hy
  have hX : ∀ y ∈ latV _ (idLat (shiftId G) (G.Λ (.grid (2 * σ + 2) 0))) (fun _ => True),
      ((F.dB σ h').jX * (F.dB σ h').pX) *ᵥ y ∈ latV _ (idLat (shiftId G) (G.Λ (.grid (2 * σ + 2) 0))) (fun _ => True) :=
    fun y hy => mulVec_latV_idLat (shiftId G) _
      (fun z hz => GlobalTheory.FinPl.FlatVacuum.mulVec_latV_of_local hΛ hΛ _ (fun v _ z hz => projX_mem (monoW v) hz) hz) hy
  have hY : ∀ y ∈ latV _ (idLat (shiftId G) (G.Λ (.grid (2 * σ + 2) 0))) (fun _ => True),
      ((F.dB σ h').jY * (F.dB σ h').pY) *ᵥ y ∈ latV _ (idLat (shiftId G) (G.Λ (.grid (2 * σ + 2) 0))) (fun _ => True) :=
    fun y hy => mulVec_latV_idLat (shiftId G) _
      (fun z hz => GlobalTheory.FinPl.FlatVacuum.mulVec_latV_of_local hΛ hΛ _ (fun v _ z hz => projY_mem (monoW v) hz) hz) hy
  obtain ⟨H1, H2⟩ := dual_parts (F.dJ (σ + 1) h) (F.dB σ h') W.ψ W.ψ_std hVsd hWsd hX hY h0
  exact ⟨fun ξ hξ => H1 ξ hξ, fun η hη => H2 η hη⟩
end GlobalTheory.AscFin.DualParts
