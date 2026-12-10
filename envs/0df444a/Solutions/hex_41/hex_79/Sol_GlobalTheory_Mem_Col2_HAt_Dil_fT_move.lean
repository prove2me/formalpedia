-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.Dil.fT_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T06:06:46.163078+00:00
-- url     : https://prove2.me/submissions/4b8c4597-2a73-42c2-af21-d302f8202b70

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_a1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjectionStatement
import Definitions.hex_64.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicRelationClassesCoordinatesStatement
import Definitions.hex_90.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlaceStatement
import Definitions.hex_c8.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiamondElementsStepLevelsStatement
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_46.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondOperatorHermitianSideLevelPrime
import Theorems.hex_29.hex_7f.Thm_GlobalTheory_Mem_Col2_HAt_Dil_mulsF_dia_mul
import Theorems.hex_13.hex_7e.Thm_GlobalTheory_LevelHecke_MovePair_mov_mulVec
import Theorems.hex_4a.hex_82.Thm_GlobalTheory_LevelHecke_MovePair_mulsF_apply
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
namespace GlobalTheory.Mem.Col2.HAt.Dil
theorem _root_.solution (S : StepLevel F E σ J T f bad) (v : HeightOneSpectrum (𝓞 F)) (hv : (T : 𝓞 F) ∈ v.asIdeal)
    (k : ℤ) (y y' δ : UPts σ J (FiniteAdeleRing (𝓞 F) F)) (hδ : IsDia S v hv k δ)
    (γ : GL (Fin n) E) (κ : S.U)
    (he : bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y'.1 = y.1 * δ.1 * κ.1) (z : Fin n → E)
    {R : Type} [Ring R] (φ : S.fM v hv ≃+ R)
    (hz' : ((bc (prV (E := E) v) y'.1)⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) (z a)) ∈
      latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb)))
    (hz : ((bc (prV (E := E) v) y.1)⁻¹).1 *ᵥ (fun a => inclE (F := F) (v.adicCompletion F) ((γ.1 *ᵥ z) a)) ∈
      latS (F := F) (v.adicCompletion F) (intV E v) (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb))) :
    φ (S.fT v hv ⟨_, hz'⟩) = (k : R) * φ (S.fT v hv ⟨_, hz⟩) := by
  have e : y.1⁻¹ * bc (inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * y'.1 = δ.1 * κ.1 := by
    rw [mul_assoc, he, mul_assoc, inv_mul_cancel_left]
  have hm := GlobalTheory.LevelHecke.MovePair.mov_mulVec v y.1 y'.1 γ z
  rw [e] at hm
  exact (GlobalTheory.LevelHecke.MovePair.mulsF_apply S v hv k _ (mulsF_dia_mul S v hv k δ hδ κ) φ _ _ hm).2 hz' hz
end GlobalTheory.Mem.Col2.HAt.Dil
