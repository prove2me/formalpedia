-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.gradedJacquetMap_jacquetRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:15:46.339567+00:00
-- url     : https://prove2.me/submissions/618bd6d1-9d34-495d-98e6-6fd184ff7ab6

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_a1.hex_bc.Def_GroundTheory_AutomorphicForms_GeometricLemmaGraded
import Theorems.hex_c0.hex_53.Thm_GroundTheory_Automorphic_Parabolic_gradedJacquetMap_apply
import Theorems.hex_bf.hex_fb.Thm_GroundTheory_Automorphic_Parabolic_cellJacquet_parabolicInd
import Theorems.hex_10.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_coe_cellJacquetMap_apply
import Theorems.hex_5e.hex_1a.Thm_GroundTheory_Automorphic_Parabolic_jacquetFiltration_le_comap
import Theorems.hex_74.hex_4a.Thm_GroundTheory_Automorphic_Parabolic_supportedIn_le_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
  {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (m : levi F n γ) (x : jacquetFiltration γ (σ := σ) Y) :
    gradedJacquetMap γ w σ hYo hCY hYQ
        ⟨jacquetRep F n γ (parabolicInd F n β σ) m x, jacquetFiltration_le_comap γ hYQ m x.2⟩ =
      invSqrtModular F n γ (leviIncl m) •
        indRep (cellLeviSub F β γ w) (cellInducing β γ w σ) m (gradedJacquetMap γ w σ hYo hCY hYQ x) := by
  obtain ⟨f, rfl⟩ := jacquetSupported_surjective (γ := γ) σ Y x
  have hmf : parabolicInd F n β σ (m : GL (Fin n) F) (f : parabolicIndSpace F n β σ) ∈
      supportedIn σ Y := supportedIn_le_comap γ hYQ (levi_le_blockUpper m.2) f.2
  have hx : (⟨jacquetRep F n γ (parabolicInd F n β σ) m (jacquetSupported γ σ Y f),
      jacquetFiltration_le_comap γ hYQ m (jacquetSupported γ σ Y f).2⟩ :
        jacquetFiltration γ (σ := σ) Y) =
      invSqrtModular F n γ (leviIncl m) • jacquetSupported γ σ Y ⟨_, hmf⟩ := by
    apply Subtype.ext
    exact jacquetRep_mk _ m _
  rw [hx, map_smul, gradedJacquetMap_apply, gradedJacquetMap_apply]
  congr 1
  apply Subtype.ext
  funext m'
  rw [coe_cellJacquetMap_apply, coe_indRep_apply, coe_cellJacquetMap_apply]
  exact cellJacquet_parabolicInd σ _ _ _
end GroundTheory.Automorphic.Parabolic
