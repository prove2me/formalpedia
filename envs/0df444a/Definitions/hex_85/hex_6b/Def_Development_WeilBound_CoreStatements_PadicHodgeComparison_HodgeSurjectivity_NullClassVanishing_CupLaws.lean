-- Prove2me | Definitions.hex_85.hex_6b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NullClassVanishing_CupLaws
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:24:30.058722+00:00
-- url     : https://prove2.me/theorems/856bbbc0-3255-5248-944e-1c031d845f32
-- title:
--   Cup Laws
-- statement:
--   Definitions and structural lemmas for Cup Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/NullClassVanishing/CupLaws.lean

import Mathlib
import Definitions.hex_84.hex_e0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_HodgeKill
import Definitions.hex_52.hex_68.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_TfBaseField
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlexanderWhitneyDiagonalSwapHomotopyStatement
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry
universe w v u
namespace CrystallineSemistableComparison.Onto.RCupLaws
open GlobalTheory.EtC
section Gen
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R}
def om {a N p : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk N) (e : a = p) : Fin (p + 1) → Fin (N + 1) :=
  fun i => α.toOrderHom (Fin.cast (by subst e; rfl) i)
theorem om_mono {a N p : ℕ} (α : SimplexCategory.mk a ⟶ SimplexCategory.mk N) (e : a = p) : Monotone (om α e) :=
  fun i j hij => α.toOrderHom.monotone ((Fin.cast_le_cast _).2 hij)
variable (P : CH.Pairing F₁ F₂ F₃) {p q : ℕ} (f : CH.Cn F₁ p) (g : CH.Cn F₂ q)
def val {N : ℕ} (s : ComposableArrows C N) (z : Pr N) : F₃.obj (s.obj (Fin.last N)) :=
  if h : z.1 = p ∧ z.2.1 = q then
    P.μ _ (CH.term F₁ s f (om z.2.2.1 h.1) (om_mono _ _)) (CH.term F₂ s g (om z.2.2.2 h.2) (om_mono _ _))
  else 0
def phi {N : ℕ} (s : ComposableArrows C N) : (Pr N →₀ ℤ) →ₗ[ℤ] F₃.obj (s.obj (Fin.last N)) :=
  Finsupp.linearCombination ℤ (val P f g s)
def hc {N : ℕ} (c : Pr N →₀ ℤ) : CH.Cn F₃ N := fun s => phi P f g s c
end Gen
end CrystallineSemistableComparison.Onto.RCupLaws


