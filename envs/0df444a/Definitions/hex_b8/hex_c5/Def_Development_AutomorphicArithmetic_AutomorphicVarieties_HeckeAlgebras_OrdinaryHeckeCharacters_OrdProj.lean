-- Prove2me | Definitions.hex_b8.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdProj
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdProj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:42:08.34117+00:00
-- url     : https://prove2.me/theorems/b8c578cc-12e3-5842-90f7-fd133072dd7c
-- title:
--   Ord Proj
-- statement:
--   Definitions and structural lemmas for Ord Proj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/OrdProj.lean

import Definitions.hex_1d.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_ContinuousTorusCharacter
import Definitions.hex_ea.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdFree
import Definitions.hex_de.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdLevel
import Definitions.hex_0a.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_DcSumEqOfMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
section
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp)
def ordProj_rel (U : Subgroup X.Ub) : Setoid (Ga × Gp) where
  r x y := ∃ γ, ∃ u ∈ U, ∃ b ∈ X.I.Iw 0, y = X.glob γ * x * ((u : Ga), b)
  iseqv :=
    { refl := fun x => ⟨1, 1, one_mem _, 1, one_mem _, by simp [← Prod.one_eq_mk]⟩
      symm := by
        rintro x y ⟨γ, u, hu, b, hb, rfl⟩
        refine ⟨γ⁻¹, u⁻¹, inv_mem hu, b⁻¹, inv_mem hb, ?_⟩
        ext <;> simp [mul_assoc]
      trans := by
        rintro x y z ⟨γ, u, hu, b, hb, rfl⟩ ⟨γ', u', hu', b', hb', rfl⟩
        refine ⟨γ' * γ, u * u', mul_mem hu hu', b * b', mul_mem hb hb', ?_⟩
        ext <;> simp [mul_assoc] }
end
section
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp) {A : Type} [CommRing A] [IsCNL A] {m : ℕ}
  (τ : X.Ub →* GL (Fin m) A) (θ : X.I.T →* Aˣ)
end


