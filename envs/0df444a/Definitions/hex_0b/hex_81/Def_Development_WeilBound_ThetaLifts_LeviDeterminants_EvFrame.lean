-- Prove2me | Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T22:51:42.187664+00:00
-- url     : https://prove2.me/theorems/0b813904-53c1-5c30-b1d3-1c1b6423697e
-- title:
--   Ev Frame
-- statement:
--   Definitions and structural lemmas for Ev Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Theorems.hex_2c.hex_83.Thm_GlobalTheory_CartanTrace_herm
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
section Alg
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S) {α β : Type} [Fintype α] [Fintype β]
def DR (J : Matrix α α S) (z : Matrix α (β ⊕ Fin 2) S) : α → S := fun i => -∑ k, J i k * c (z k (.inr 0))
def DL (J : Matrix β β S) (z : Matrix (α ⊕ Fin 2) β S) : β → S := fun j => ∑ l, J j l * c (z (.inr 0) l)
end Alg
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
structure FrOK (σ : E →ₐ[F] E) {m m₁ : ℕ} (Y : Spc F E m) (Y₁ : Spc F E m₁) (H : Plane E m m₁) (η : ℤ)
    (Q : Matrix (Fin m₁ ⊕ Fin 2) (Fin m) E) : Prop where
  pq : incM F (frame H) * incM F Q = 1
  gram : (incM F (frame H))ᵀ * incM F Y.J * (incM F (frame H)).map (cA σ) =
    Matrix.fromBlocks (incM F Y₁.J) 0 0 !![0, 1; (η : AE F E), 0]
  herm : ∀ i j, cA σ (incM F Y.J j i) = η * incM F Y.J i j
  herm₁ : ∀ i j, cA σ (incM F Y₁.J j i) = η * incM F Y₁.J i j
  qx : incM F Q *ᵥ incV F H.x = Pi.single (.inr 0) 1
  qy : incM F Q *ᵥ incV F H.y = Pi.single (.inr 1) 1
  qi : incM F Q * incM F H.ι = Matrix.fromRows 1 0
  low : ∀ u ∈ Y.L, Q.submatrix .inl id *ᵥ u ∈ Y₁.L
  msk : ∀ c s t : ℤ, ∃ A : Matrix (Fin m) (Fin m) E, (∀ u ∈ Y.L, A *ᵥ u ∈ Y.L) ∧
    incM F Q * incM F A = mask (AE F E) m₁ c s t * incM F Q
end PositivityTheory.ThKF0


