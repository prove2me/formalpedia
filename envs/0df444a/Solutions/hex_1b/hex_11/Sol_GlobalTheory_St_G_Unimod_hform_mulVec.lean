-- Prove2me | solution 1 for GlobalTheory.St.G.Unimod.hform_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:30.961671+00:00
-- url     : https://prove2.me/submissions/536cefe4-ba35-474e-8b48-520aa5adde2c

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_5b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsEqTransposeMulMapOfIdempotent
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_e6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsPrincipalIdealRingSemiLoc
import Definitions.hex_da.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalUnitaryOfSelfDualAtPlace
import Theorems.hex_73.hex_d4.Thm_GlobalTheory_St_G_Unimod_hform_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.Unimod
variable {A : Type} [CommRing A] {n : ℕ} (c : A →+* A)
namespace GlobalTheory.St.G.Unimod
theorem _root_.solution (J g : Matrix (Fin n) (Fin n) A) (x y : Fin n → A) :
    hform c J (g *ᵥ x) (g *ᵥ y) = hform c (cT c g * J * g) x y := by
  have h : (fun i => c ((g *ᵥ x) i)) = g.map c *ᵥ fun i => c (x i) :=
    funext fun i => RingHom.map_mulVec c g x i
  rw [hform_eq, hform_eq]
  change (fun i => c ((g *ᵥ x) i)) ⬝ᵥ _ = (fun i => c (x i)) ⬝ᵥ _
  rw [h, cT, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec _ (g.map c)ᵀ,
    Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
end GlobalTheory.St.G.Unimod
