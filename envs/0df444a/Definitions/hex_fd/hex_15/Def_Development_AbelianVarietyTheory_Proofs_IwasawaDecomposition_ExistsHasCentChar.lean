-- Prove2me | Definitions.hex_fd.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHasCentChar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:07:12.639063+00:00
-- url     : https://prove2.me/theorems/fd15f2b3-71cf-513e-b764-f84868d5aa64
-- title:
--   Exists Has Cent Char
-- statement:
--   Definitions and structural lemmas for Exists Has Cent Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHasCentChar.lean

import Mathlib
import Definitions.hex_67.hex_88.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitaryOfCharIff
import Definitions.hex_33.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QdetTopThreeOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
namespace GlobalTheory.CuspRep.Central
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
abbrev scL (a : ℕ) (z : Cinf E) : Lie E a := toL (Matrix.diagonal fun _ => z)
abbrev rs (a : ℕ) (z : Ideles E) : Module.End ℂ (Sm E a) := rt E a (GeneralLinearGroup.scalar (Fin a) z)
def scal (π : CuspSub E a) : Submonoid (Ideles E) where
  carrier := {z | ∃ c : ℂ, ∀ ψ ∈ π.V, rs a z ψ = c • ψ}
  one_mem' := ⟨1, fun ψ _ => by rw [rs, map_one, map_one, one_smul]; rfl⟩
  mul_mem' := by
    rintro h h' ⟨c, hc⟩ ⟨c', hc'⟩
    exact ⟨c' * c, fun ψ hψ => by
      rw [rs, map_mul, map_mul, Module.End.mul_apply, hc' ψ hψ, map_smul, hc ψ hψ, smul_smul]⟩
end GlobalTheory.CuspRep.Central


