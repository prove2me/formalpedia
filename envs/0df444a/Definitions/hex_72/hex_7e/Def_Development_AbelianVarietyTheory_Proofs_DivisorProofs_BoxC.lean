-- Prove2me | Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:59:46.517493+00:00
-- url     : https://prove2.me/theorems/727ecd9c-489b-59c1-bbca-5fcb994c379d
-- title:
--   Box C
-- statement:
--   Definitions and structural lemmas for Box C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxC.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
namespace GlobalTheory.DblDatum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def topC {n d : ℕ} (u : Matrix (Fin n) (Fin (d + d)) (AE F E)) : Matrix (Fin n) (Fin d) (AE F E) :=
  u.submatrix id (finSumFinEquiv ∘ Sum.inl)
def botC {n d : ℕ} (u : Matrix (Fin n) (Fin (d + d)) (AE F E)) : Matrix (Fin n) (Fin d) (AE F E) :=
  u.submatrix id (finSumFinEquiv ∘ Sum.inr)
def dblE {σ : E →ₐ[F] E} {n d : ℕ} {JX : Matrix (Fin n) (Fin n) E} {JW : Matrix (Fin d) (Fin d) E} {κ : Type} [Fintype κ]
    (co : Darboux (symp (R := AF F) (cA σ) (-1) (incM F JX) (incM F JW)) κ)
    (u : Matrix (Fin n) (Fin (d + d)) (AE F E)) : (κ ⊕ κ → AF F) × (κ ⊕ κ → AF F) :=
  (Sum.elim (co.e (topC u)).1 (co.e (botC u)).1, Sum.elim (co.e (topC u)).2 (-(co.e (botC u)).2))
def boxC {κ : Type} (φ₁ φ₂ : (κ → AF F) → ℂ) : (κ ⊕ κ → AF F) → ℂ :=
  boxFun φ₁ fun x => star (φ₂ x)
end GlobalTheory.DblDatum
end


