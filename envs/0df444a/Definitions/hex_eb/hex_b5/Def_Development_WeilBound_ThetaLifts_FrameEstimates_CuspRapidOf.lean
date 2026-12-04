-- Prove2me | Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
-- name    : Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T09:58:01.662189+00:00
-- url     : https://prove2.me/theorems/ebb55475-7677-5fb5-8894-98f3d4b6db7c
-- title:
--   Cusp Rapid Of
-- statement:
--   Definitions and structural lemmas for Cusp Rapid Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CuspRapidOf.lean

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_85.hex_45.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatMeas
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.SiegelSet GlobalTheory.Orb Matrix
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n r : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace CuspR
open LatticeQuotientMeasure
def rat (H : Subgroup (GL (Fin n) (AE F E))) : Subgroup H :=
  (Matrix.GeneralLinearGroup.map (n := Fin n) (inclR (F := F) (E := E) (AF F))).range.subgroupOf H
def unip (H : Subgroup (GL (Fin n) (AE F E))) (U : Submodule E (Fin n → E)) (P : (Fin n → E) → Prop) : Subgroup H :=
  Subgroup.closure {m | (∀ u ∈ U, m.1.1 *ᵥ incV F u = incV F u) ∧ ∀ z : Fin n → E, P z →
    m.1.1 *ᵥ incV F z - incV F z ∈ Submodule.span (AE F E) (incV F '' (U : Set (Fin n → E)))}
def Van {H : Subgroup (GL (Fin n) (AE F E))} (Γ N : Subgroup H) (f : H → ℂ) : Prop :=
  letI : MeasurableSpace H := borel H
  ∀ (μ : Measure N) (𝓕 : Set N), μ.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf N) 𝓕 μ →
    ∀ h, ∫ u in 𝓕, f (u.1 * h) ∂μ = 0
def lines (H : Subgroup (GL (Fin n) (AE F E))) : Set (Multiplicative ℝ →* H) :=
  {γ | Continuous γ ∧ ∀ t, At (evI F) ((γ t).1.1 - 1)}
def linesG (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) : Set (Multiplicative ℝ →* GAd σ J) := lines (HR (AF F) σ J)
end CuspR
end PositivityTheory.ThKEst
end


