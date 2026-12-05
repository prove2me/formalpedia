-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.loc_mem_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:36.87639+00:00
-- url     : https://prove2.me/submissions/64a9d9e7-0248-45de-8704-fddf1c880e13

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_a2.hex_28.Thm_Formalism_UG_P_afsplitU_mem
import Theorems.hex_b8.hex_1a.Thm_GlobalTheory_Mem_Col2_LevRead_bc_afsplitU_ne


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
theorem _root_.solution (S : StepLevel F E σ J T f bad) {x : GL (Fin n) (E ⊗[F] v.adicCompletion F)}
    (hx : x ∈ UPts σ J (v.adicCompletion F)) : afsplitU v x 1 ∈ S.U ↔ x ∈ S.Uloc v := by
  rw [S.U_eq]
  refine ⟨fun h1 => afsplit_right1 v x 1 ▸ h1.2 v, fun h1 => ⟨afsplitU_mem v _ _ x 1 hx (one_mem _), fun v' => ?_⟩⟩
  by_cases e : v' = v
  · subst e
    rwa [afsplit_right1]
  · rw [bc_afsplitU_ne e]
    exact one_mem _
end GlobalTheory.Mem.Col2.TC.GLev0
