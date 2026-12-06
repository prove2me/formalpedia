-- Prove2me | Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:37:04.921455+00:00
-- url     : https://prove2.me/theorems/c8c9a040-0716-51ad-94d4-99e4e30c0c3d
-- title:
--   Le Socle Over Of Simple
-- statement:
--   Definitions and structural lemmas for Le Socle Over Of Simple, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeSocleOverOfSimple.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThKLocSS
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def OpStable (T : Set (Module.End ℂ V)) (P : Submodule ℂ V) : Prop := ∀ t ∈ T, ∀ x ∈ P, t x ∈ P
def IsSimpleOver (T : Set (Module.End ℂ V)) (N S : Submodule ℂ V) : Prop :=
  N < S ∧ OpStable T S ∧ ∀ S' : Submodule ℂ V, N ≤ S' → S' ≤ S → OpStable T S' → S' = N ∨ S' = S
def socleOver (T : Set (Module.End ℂ V)) (N D : Submodule ℂ V) : Submodule ℂ V :=
  N ⊔ sSup {S | S ≤ D ∧ IsSimpleOver T N S}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
def opsAt {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (om : Rep σ Y W) (v : Pl F) : Set (Module.End ℂ (Fn F n d)) :=
  (fun h => om (1, h)) '' UAt σ W (evFin F v)
end GlobalTheory.ThKLocSS
end


