-- Prove2me | Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:14:49.110353+00:00
-- url     : https://prove2.me/theorems/6245f490-3818-5d4d-a2fa-5c2432a34d7e
-- title:
--   Unitary To Doubled First Factor Big Cell Inert Place
-- statement:
--   Definitions and structural lemmas for Unitary To Doubled First Factor Big Cell Inert Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToDoubledFirstFactorBigCellInertPlace.lean

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def Keeps {d : ℕ} (W : Spc F E d) (v : Pl F) (X : Matrix (Fin d) (Fin d) (AE F E)) : Prop :=
  ∀ z ∈ GlobalTheory.InertSph.latAt W v, X *ᵥ z ∈ GlobalTheory.InertSph.latAt W v
section Keeps
variable {d : ℕ} {W : Spc F E d} {v : Pl F}
end Keeps
section Supp
variable {n : Type} [Fintype n] {v : Pl F}
end Supp
section Group
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
open GlobalTheory.InertDbl
end Group
end GlobalTheory.InertBigCell
namespace GlobalTheory.InertBigCell
open Matrix GlobalTheory.InertDbl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Cell
variable {σ : E →ₐ[F] E} {d : ℕ} {W : Spc F E d} {v : Pl F}
end Cell
end GlobalTheory.InertBigCell


