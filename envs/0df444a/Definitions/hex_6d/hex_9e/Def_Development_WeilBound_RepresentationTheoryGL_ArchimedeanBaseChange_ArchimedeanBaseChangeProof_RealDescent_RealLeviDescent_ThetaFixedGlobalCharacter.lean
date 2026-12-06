-- Prove2me | Definitions.hex_6d.hex_9e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaFixedGlobalCharacter
-- name    : Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_ThetaFixedGlobalCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:14:30.374973+00:00
-- url     : https://prove2.me/theorems/6d9e2852-993d-58aa-a3f4-17da4414519a
-- title:
--   Theta Fixed Global Character
-- statement:
--   Definitions and structural lemmas for Theta Fixed Global Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/ThetaFixedGlobalCharacter.lean

import Definitions.hex_cb.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_PowerBoundFastDecay
import Definitions.hex_b7.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_ExtraTop
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E
open scoped ComplexConjugate
namespace PositivityTheory.Rg.BcB.Desc
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (E n) in

def infAt (w : InfinitePlace E) : GA E n →* PositivityTheory.RgTw.G n :=
  Matrix.GeneralLinearGroup.map ((Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w).comp (pInf E))
variable (E n) in

def finOf : GA E n →* GL (Fin n) (Af E) := Matrix.GeneralLinearGroup.map (pFin E)
variable (E n) in

def thetaF (g : GL (Fin n) (Af E)) : GL (Fin n) (Af E) := finOf E n (thetaA E n (finGL E n g))
def IsHeckeF (K : Subgroup (GL (Fin n) (Af E))) (h : GL (Fin n) (Af E) → ℂ) : Prop :=
  HasCompactSupport h ∧ ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g, h (k₁ * g * k₂) = h g
def heckeOp [MeasurableSpace (GL (Fin n) (Af E))] (μf : Measure (GL (Fin n) (Af E))) (h : GL (Fin n) (Af E) → ℂ)
    (φ : GA E n → ℂ) : GA E n → ℂ :=
  fun x => ∫ g, h g * φ (x * finGL E n g) ∂μf
def phiProd (lam : InfinitePlace E → Fin n → ℤ)
    (k : ∀ w, PositivityTheory.RgTw.Mat n → ((PositivityTheory.RgBcC.lefE n (lam w)).V →L[ℂ] (PositivityTheory.RgBcC.lefE n (lam w)).V))
    (h : GL (Fin n) (Af E) → ℂ) (y : H E n 0) : ℂ :=
  (∏ w, PositivityTheory.RgBcC.phiOf (PositivityTheory.RgBcC.lefE n (lam w)) (PositivityTheory.RgBcC.lefT n (lam w)) (k w) (infAt E n w y.1)) *
    h (finOf E n y.1)
def ThetaFixedGlobalCharacter : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ), 1 ≤ n → ∀ π : CuspSub E n, (CG.mk π).IsRegAlg →
    ThetaFix π → ∀ lam : InfinitePlace E → Fin n → ℤ, (∀ w, Antitone (lam w)) →
    (∀ w, HasInfCharGL π.V w.embedding (Multiset.map (PositivityTheory.RgBcC.infOf (lam w) true) Finset.univ.val) ∧
      HasInfCharGL π.V (ComplexEmbedding.conjugate w.embedding)
        (Multiset.map (PositivityTheory.RgBcC.infOf (lam w) false) Finset.univ.val)) →
    ∀ K : Subgroup (GL (Fin n) (Af E)), IsOpen (K : Set (GL (Fin n) (Af E))) → IsCompact (K : Set (GL (Fin n) (Af E))) →
    (∀ k ∈ K, thetaF E n k ∈ K) → (∃ ψ ∈ π.V, ψ ≠ 0 ∧ ∀ k ∈ K, finRep E n k ψ = ψ) →
    ∀ [MeasurableSpace (PositivityTheory.RgTw.G n)] [BorelSpace (PositivityTheory.RgTw.G n)] (μC : Measure (PositivityTheory.RgTw.G n))
      [μC.IsHaarMeasure] [MeasurableSpace (GL (Fin n) (Af E))] [BorelSpace (GL (Fin n) (Af E))]
      (μf : Measure (GL (Fin n) (Af E))) [μf.IsHaarMeasure] (μ : Measure (H E n 0)) [μ.IsHaarMeasure],
    ∃ (Y : Submodule ℂ (Sm E n)) (ρ : (GL (Fin n) (Af E) → ℂ) → Module.End ℂ Y) (A : Module.End ℂ Y) (c : ℂ),
      Y ≤ π.V ∧ FiniteDimensional ℂ Y ∧ Y ≠ ⊥ ∧ (∀ y ∈ Y, ∀ k ∈ K, finRep E n k y = y) ∧
      (∀ h, IsHeckeF K h → ∀ y : Y, (((ρ h y : Y) : Sm E n) : GA E n → ℂ) = heckeOp μf h ((y : Sm E n) : GA E n → ℂ)) ∧
      (∀ W : Submodule ℂ Y, (∀ h, IsHeckeF K h → ∀ y ∈ W, ρ h y ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      A * A = 1 ∧ (∀ h, IsHeckeF K h → A * ρ h = ρ (fun g => h (thetaF E n g)) * A) ∧ c ≠ 0 ∧
      ∀ (k : ∀ w, PositivityTheory.RgTw.Mat n → ((PositivityTheory.RgBcC.lefE n (lam w)).V →L[ℂ] (PositivityTheory.RgBcC.lefE n (lam w)).V))
        (val : InfinitePlace E → PositivityTheory.RgBcC.Inf n → ℂ) (T : InfinitePlace E → ℝ),
        (∀ w, PositivityTheory.RgBcC.IsMult μC (PositivityTheory.RgBcC.lefE n (lam w)) (k w) (val w) (T w)) →
        ∀ h, IsHeckeF K h →
          IsTwTr μ π (phiProd lam k h) (c * (∏ w, val w (PositivityTheory.RgBcC.infOf (lam w))) * LinearMap.trace ℂ Y (ρ h * A))
end PositivityTheory.Rg.BcB.Desc
end


