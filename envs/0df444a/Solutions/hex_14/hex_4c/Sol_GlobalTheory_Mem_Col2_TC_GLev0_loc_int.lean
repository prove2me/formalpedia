-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.loc_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:38.207713+00:00
-- url     : https://prove2.me/submissions/b977282a-8b80-45b9-81d0-7b2e39fcf184

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_37.hex_f4.Thm_Formalism_UG_P_afsplitC_int
import Theorems.hex_bd.hex_ff.Thm_Formalism_UG_P_afsplitU_inv_coe
import Theorems.hex_6c.hex_ee.Thm_Formalism_UG_P_afsplit_one_mem
import Theorems.hex_77.hex_66.Thm_GlobalTheory_Mem_Col2_LevRead_entry_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution {L : Submodule (𝓞 E) (Fin n → E)}
    (hL : ∀ y, y ∈ latS (F := F) (v.adicCompletion F) (intV E v) L ↔ ∀ b, y b ∈ intV E v)
    {x : GL (Fin n) (E ⊗[F] v.adicCompletion F)} (hx : x ∈ levelVL σ J v L) :
    (∀ a b, (afsplitU v x 1).1 a b ∈ RInt F E) ∧ (∀ a b, ((afsplitU v x 1)⁻¹).1 a b ∈ RInt F E) ∧
      ∀ a b, ((afsplitU v x 1)⁻¹⁻¹).1 a b ∈ RInt F E := by
  have h1 : ∀ a b, (afsplitU v x 1).1 a b ∈ RInt F E := afsplitC_int v _ _ (entry_mem hL hx) (afsplit_one_mem _)
  refine ⟨h1, fun a b => ?_, by rwa [inv_inv]⟩
  rw [afsplitU_inv_coe, inv_one]
  exact afsplitC_int v _ _ (entry_mem hL (inv_mem hx)) (afsplit_one_mem _) a b
end GlobalTheory.Mem.Col2.TC.GLev0
