-- Prove2me | Definitions.hex_a8.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinCrystalline_TypeSt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:57:28.544212+00:00
-- url     : https://prove2.me/theorems/a8b74c38-9997-5a20-8b0f-e457e64e0bf9
-- title:
--   Type St
-- statement:
--   Definitions and structural lemmas for Type St, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KisinCrystalline/TypeSt.lean

import Definitions.hex_04.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KisinDefs
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Lit
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.Loc TensorProduct GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] {B V : Type} [CommRing B] [Algebra ℚ_[l] B] [AddCommGroup V] [Module B V]
  [Module ℚ_[l] V] [IsScalarTower ℚ_[l] B V] (K : FinExt l) (ρ : Representation B ↥(GK K) V)
def TypeSt (n : ℕ) (t : ↥(GK K) → B) : Prop :=
  ∃ x : Fin n → V ⊗[ℚ_[l]] Bst (PP l), (∀ a, x a ∈ Dpst (PP l) (resCoef ℚ_[l] ρ)) ∧
    (∀ y ∈ Dpst (PP l) (resCoef ℚ_[l] ρ), ∃! c : Fin n → B ⊗[ℚ_[l]] ↥(MaximalUnramifiedExtension l),
      y = ∑ a, Thick.sm V (Bst (PP l)) (c a) (x a)) ∧
    ∀ γ : ↥(GK K), (γ : GQ l) ∈ Iq l → ∀ M : Matrix (Fin n) (Fin n) (B ⊗[ℚ_[l]] ↥(MaximalUnramifiedExtension l)),
      (∀ b, stRep (PP l) (resCoef ℚ_[l] ρ) γ (x b) = ∑ a, Thick.sm V (Bst (PP l)) (M a b) (x a)) →
      M.trace = t γ ⊗ₜ[ℚ_[l]] 1
end UpperTheory.V.Lit


