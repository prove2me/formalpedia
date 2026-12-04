-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.SameOff.mem_latS_mulLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:08:35.542408+00:00
-- url     : https://prove2.me/submissions/68e84c04-8960-4fd8-a789-34657d4950f4

import Mathlib
import Definitions.hex_aa.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmulLk
import Definitions.hex_4e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemStabGLAdeleIff
import Definitions.hex_a3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicLatticeCompletionLocalGlobal
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_aa.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MulVecMemLocLatIffOfFrame
import Definitions.hex_00.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulEqInteger
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicConjugateCharacterStandardForms
import Theorems.hex_79.hex_94.Thm_GlobalTheory_Mem_Col2_SameOff_mulVec_mem_latS
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv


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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.SameOff
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.SameOff
theorem _root_.solution (R : Type) [CommRing R] [Algebra F R] (S : Subring (E ⊗[F] R)) (γ : GL (Fin n) E)
    (L : Submodule (𝓞 E) (Fin n → E)) (X : Fin n → E ⊗[F] R) :
    X ∈ Formalism.UG.latS (F := F) R S (Formalism.L2.Forms.mulLat γ.1 L) ↔
      ((Formalism.UG.bc (Formalism.UG.inclE (F := F) R) γ)⁻¹).1 *ᵥ X ∈ Formalism.UG.latS (F := F) R S L := by
  constructor
  · intro hX
    rw [← map_inv]
    refine mulVec_mem_latS R S (γ⁻¹).1 ?_ hX
    rintro _ ⟨x, hx, rfl⟩
    show (γ⁻¹).1 *ᵥ (γ.1 *ᵥ x) ∈ L
    rwa [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  · intro hX
    have h := mulVec_mem_latS R S γ.1 (M := Formalism.L2.Forms.mulLat γ.1 L) (fun x hx => ⟨x, hx, rfl⟩) hX
    have e : γ.1.map (Formalism.UG.inclE (F := F) R) = (Formalism.UG.bc (Formalism.UG.inclE (F := F) R) γ).1 := rfl
    rwa [e, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] at h
end GlobalTheory.Mem.Col2.SameOff
