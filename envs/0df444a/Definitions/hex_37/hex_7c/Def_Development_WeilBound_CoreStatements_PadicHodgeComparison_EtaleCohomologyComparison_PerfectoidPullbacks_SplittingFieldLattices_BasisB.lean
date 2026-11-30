-- Prove2me | Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T20:25:41.695472+00:00
-- url     : https://prove2.me/theorems/377c1466-ce6b-57d8-83a0-959ba4688a64
-- title:
--   Basis B
-- statement:
--   Definitions and structural lemmas for Basis B, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/SplittingFieldLattices/BasisB.lean

import Mathlib
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
namespace CrystallineSemistableComparison.Pb
def BcOn (single : Prop) : Prop := ∀ {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {I : Ideal A} (γ : DividedPowers I) (l s m : ℕ)
    (hO : TFBase (dividedPowersBot O) l s) (hA : TFBase γ l s) (S : GrSplit O γ m) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) (𝒱 : Set X.Opens),
    (single ∧ (∃ V d, 𝒱 = {V} ∧ Nonempty (Coord q V d)) ∨ ¬ single ∧ Nonempty (Cov q) ∧ sSup 𝒱 = ⊤) →
    ∀ (r r' : ℤ), r ≤ r' → r' ≤ s → ∀ (ha : ∀ (i : Fin m) n, (smO γ q l s 𝒱).LeC (S.ν i n) (sFil _ (r - i)) (sFil _ r))
      (hb : ∀ (i : Fin m) n, (smO γ q l s 𝒱).LeC (S.ν i n) (sFil _ (r' - i)) (sFil _ r')) (j : ℕ),
    Tens O (N := S.N) (M := fun i => HQ (TO q l s 𝒱) (r - i) (r' - i) j) (M' := HQ (TS γ q l s 𝒱) r r' j)
      fun i n x => ((smO γ q l s 𝒱).sqC (S.ν i n) (ha i n) (hb i n)).pull j x
def FinO : Prop := ∀ {O : Type} [CommRing O] [IsNoetherianRing O] (l s : ℕ) (hb : TFBase (dividedPowersBot O) l s) {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of O)) [IsProper q] (U : Cov q) (𝒱 : Set X.Opens) (h𝒱 : sSup 𝒱 = ⊤) (r r' : ℤ), r ≤ r' → r' ≤ s →
    ∀ j, Module.Finite O (HQ (TO q l s 𝒱) r r' j)
def AfgA : Prop := ∀ {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] {I : Ideal A}
    (γ : DividedPowers I) (l s m : ℕ), (∀ a : O, a ≠ 0 → ∃ k : ℕ, a ∣ (l : O) ^ k) → TFBase (dividedPowersBot O) l s →
    LatBase γ l m → m ≤ s → ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) [IsProper q] (U : Cov q) (𝒱 : Set X.Opens)
    (h𝒱 : sSup 𝒱 = ⊤) (r r' : ℤ), r ≤ r' → r' ≤ s → ∀ j, AFG (l : A) (HQ (TS γ q l s 𝒱) r r' j)
def LiftP {b : Base} {L : b.Fun} (Q : ObjectProperty (Thick L)) (c : b.R) (s : ℤ) (j e : ℕ) : Prop :=
  (∀ x : ∀ n, HM Q none (c ^ n) j, (∀ n, trM Q none c n j (x (n + 1)) = x n) →
    ∃ z : HO Q j, ∀ n, redM Q none (c ^ n) j z = c ^ e • x n) ∧
  (∀ z : HO Q j, (∀ n, redM Q none (c ^ n) j z = 0) → c ^ e • z = 0) ∧
  ∀ r : ℤ, r ≤ s → ∀ z : HO Q j, (∀ n, redM Q (some r) (c ^ n) j z = 0) → c ^ e • quoM Q r j z = 0
def LiftA : Prop := ∀ {O A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CommRing A] [Algebra O A] {I : Ideal A}
    (γ : DividedPowers I) (l s m : ℕ), (∀ a : O, a ≠ 0 → ∃ k : ℕ, a ∣ (l : O) ^ k) → TFBase (dividedPowersBot O) l s →
    LatBase γ l m → m ≤ s → ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of O)) [IsProper q] (U : Cov q) (𝒱 : Set X.Opens)
    (h𝒱 : sSup 𝒱 = ⊤) (j : ℕ), ∃ e : ℕ, LiftP (TS γ q l s 𝒱) (l : A) s j e
def BasisB : Prop := ∀ {K B : Type} [Field K] [CharZero K] [CommRing B] [Algebra K B] {I : Ideal B} (γ : DividedPowers I) (s m : ℕ),
    pdP γ m = ⊥ → m ≤ s → ∀ {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Cov q), (∀ α, U.d α + m ≤ s) →
    ∀ (𝒱 : Set X.Opens) (h𝒱 : sSup 𝒱 = ⊤) (j : ℕ) {a : ℕ} (bs : Module.Basis (Fin a) K (HdR q j)),
    (∀ w : HO (TS γ q 1 s 𝒱) j, ∃! g : Fin a → B, w = ∑ t, g t • muB γ q 1 s 𝒱 j (bs t)) ∧
    ∀ (r : ℕ), r ≤ s → ∀ g : Fin a → B, quoM _ r j (∑ t, g t • muB γ q 1 s 𝒱 j (bs t)) = 0 →
      ∀ (c : ℕ) (φ : Module.Dual K (HdR q j)), (∀ h ∈ FilR q j (c + 1), φ h = 0) →
        ∑ t, g t * algebraMap K B (φ (bs t)) ∈ pdP γ (r - c)
end CrystallineSemistableComparison.Pb


