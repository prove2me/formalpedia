-- Prove2me | Definitions.hex_28.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_AffineHodgeIsomorphisms_IsFormT
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T20:52:06.618489+00:00
-- url     : https://prove2.me/theorems/283e71a4-b0a7-5fa1-8507-6bd09e7150f2
-- title:
--   Is Form T
-- statement:
--   Definitions and structural lemmas for Is Form T, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/AffineHodgeIsomorphisms/IsFormT.lean

import Mathlib
import Definitions.hex_45.hex_e2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_HodgeC
import Definitions.hex_e8.hex_c0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormLaws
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
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Om.L2
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
theorem inTop (T : Thick (smFun X q)) :
    InU (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ T := by
  intro x _
  trivial
structure LiftsT where
  v : ∀ T : Thick (smFun X q), Γ(X, ⊤) → T.B
  hv : ∀ T g, Ideal.Quotient.mk T.J (v T g) =
    ev (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) T (inTop q T) g
variable {q}
def LiftsT.form (Λ : LiftsT q) {a : ℕ} (g₀ : Γ(X, ⊤)) (g : Fin a → Γ(X, ⊤))
    (s : ComposableArrows (Thick (smFun X q)) a) : (s.obj (Fin.last a)).B :=
  Λ.v _ g₀ * ∏ k : Fin a, ((s.map (homOfLE (Fin.le_last k.succ))).φ (Λ.v _ (g k)) -
    (s.map (homOfLE (Fin.le_last k.castSucc))).φ (Λ.v _ (g k)))
variable (q)
def IsFormT {a : ℕ} (g₀ : Γ(X, ⊤)) (g : Fin a → Γ(X, ⊤)) (c : Hdg q a a) : Prop :=
  ∀ Λ : LiftsT q, Rep (thFil (smFun X q) (a : ℤ)) (thFil (smFun X q) ((a : ℤ) + 1)) (Λ.form g₀ g)
    (show CH.H (grT (smFun X q) a) a from c)
abbrev gForm {a : ℕ} (g₀ : Γ(X, ⊤)) (g : Fin a → Γ(X, ⊤)) : GlobalTheory.CechDR.OmU q ⊤ a :=
  CrystallineSemistableComparison.Onto.form K (A := GlobalTheory.CechDR.Sec q ⊤) g₀ g
def IsOmT (a : ℕ) (e : Hdg q a a ≃ₗ[K] GlobalTheory.CechDR.OmU q ⊤ a) : Prop :=
  ∀ (g₀ : Γ(X, ⊤)) (g : Fin a → Γ(X, ⊤)), IsFormT q g₀ g (e.symm (gForm q g₀ g))
end CrystallineSemistableComparison.Om.L2


