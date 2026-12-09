-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.HAt.FvOff.fT_adStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-09T20:37:58.911761+00:00
-- url     : https://prove2.me/submissions/ecf408c2-a51f-4fcb-94ec-33ce6c0c89b9

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_2e.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryCompletionMapsDualLattices
import Definitions.hex_ce.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPairMovedOfMultipliesLocalFunctional
import Definitions.hex_4e.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MiddleStepOneLevelProjectionEqChartProjection
import Definitions.hex_c5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalEqOfClassesRelatedAtPlace
import Theorems.hex_b5.hex_25.Thm_GlobalTheory_Mem_Col2_HAt_FvOff_fT_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.HAt Matrix
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.HAt GlobalTheory.Mem.Col2.HAt.FvOff
open Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.Col2.HAt.FvOff
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
    (S : StepLevel F E σ J T f bad) (w w' : HeightOneSpectrum (𝓞 F)) (hw : (T : 𝓞 F) ∈ w'.asIdeal) (hne : w' ≠ w)
    (y y' : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) E)
    (hA : Formalism.L2.Herm.AdStep σ J S.U y y' γ w) (z z' : Fin n → E) (hz : z = γ.1 *ᵥ z')
    (hx : ((bc (prV (E := E) w') y)⁻¹).1 *ᵥ (fun a => inclE (F := F) (w'.adicCompletion F) (z a)) ∈
      latS (F := F) (w'.adicCompletion F) (intV E w') (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb)))
    (hx' : ((bc (prV (E := E) w') y')⁻¹).1 *ᵥ (fun a => inclE (F := F) (w'.adicCompletion F) (z' a)) ∈
      latS (F := F) (w'.adicCompletion F) (intV E w') (Submodule.span (𝓞 E) (dualSet (σ : E →+* E) J S.Lb))) :
    S.fT w' hw ⟨_, hx'⟩ = S.fT w' hw ⟨_, hx⟩ := by
  obtain ⟨κ, hκ, η, -, hη, he⟩ := hA
  subst hz
  exact fT_move S w' hw y y' η κ γ hκ (hη _ hne) he z' hx hx'
end GlobalTheory.Mem.Col2.HAt.FvOff
