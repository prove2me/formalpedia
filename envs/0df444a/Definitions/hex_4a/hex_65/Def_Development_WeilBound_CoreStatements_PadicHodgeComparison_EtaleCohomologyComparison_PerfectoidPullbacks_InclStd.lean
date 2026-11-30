-- Prove2me | Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:07:25.823535+00:00
-- url     : https://prove2.me/theorems/4a65451d-7b97-53a2-a175-0959fa4bc925
-- title:
--   Incl Std
-- statement:
--   Definitions and structural lemmas for Incl Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/InclStd.lean

import Mathlib
import Definitions.hex_d4.hex_86.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SEqOne
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero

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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
def stdI {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) (r : Option ℤ) (c : b.R) : IdF (sP Q).A :=
  (match r with
    | none => IdF.bot _
    | some r => sFil Q r).sup (IdF.span _ c)
def FlatT {b : Base} {L : b.Fun} : ObjectProperty (Thick L) := fun T => T.i.Flat
def Used {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) : Prop :=
  (b.p = 0 ∧ ∃ l s, Q = TF l s) ∨ (b.p ≠ 0 ∧ (Q = ⊤ ∨ Q = FlatT))
structure TFBase {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I) (l s : ℕ) : Prop where
  nil : pdP γ s = ⊥
  tf : ∀ (r : ℕ) (x : R), (l : R) * x ∈ pdP γ r → x ∈ pdP γ r
  dv : ∀ n : ℕ, n ≠ 0 → ∃ (k : ℕ) (u : R), (n : R) * u = (l : R) ^ k
section K
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
abbrev KS (s : ℕ) (𝒱 : Set X.Opens) : ObjectProperty (Thick (smFun X q)) :=
  St (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (TF 1 s) 𝒱
def resK (Q : ObjectProperty (Thick (smFun X q))) (j : ℕ) : HdR q j →ₗ[K] HO Q j := (CH.Mor.restrict (O (smFun X q)) Q.ι).pull j
def quoK (Q : ObjectProperty (Thick (smFun X q))) (r : ℤ) (j : ℕ) : HdR q j →ₗ[K] HQ Q 0 r j :=
  ((toSq (sFil Q 0) (sFil Q r) fun T => T.obj.pdPow_zero).pull j).comp (resK q Q j)
def cupK {i j n : ℕ} (h : i + j = n) (x : HdR q i) (y : HdR q j) : HdR q n := (CH.mulP (thA (smFun X q))).cup h x y
def oneK : HdR q 0 := CH.oneH (thA (smFun X q))
def powK (x : HdR q 2) : ∀ k : ℕ, HdR q (2 * k)
  | 0 => oneK q
  | k + 1 => cupK q (by omega) (powK x k) x
end K
end CrystallineSemistableComparison.Pb


