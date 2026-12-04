-- Prove2me | Definitions.hex_0e.hex_28.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DIsoDR0
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_DIsoDR0
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:37:11.991426+00:00
-- url     : https://prove2.me/theorems/0e28f1b0-c039-5b26-a8d7-7951a2aa6b62
-- title:
--   DIso DR0
-- statement:
--   Definitions and structural lemmas for DIso DR0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/DIsoDR0.lean

import Mathlib
import Definitions.hex_6f.hex_d3.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_IsUnitWitt
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull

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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
abbrev Lim (r : Res l K) (M : Model l K) (j : ℕ) : Type 1 := (Wc.HS l (B.schFn M.p) r.ρ j).lim
def LimCup (r : Res l K) (M : Model l K) {i j n : ℕ} (h : i + j = n) (x : Lim r M i) (y : Lim r M j) (z : Lim r M n) : Prop :=
  ∀ m, z.1 m = (CH.mulP (Wc.OA l (B.schFn M.p) r.ρ m)).cup h (x.1 m) (y.1 m)
def LimOne (r : Res l K) (M : Model l K) (x : Lim r M 0) : Prop := ∀ m, x.1 m = CH.oneH (Wc.OA l (B.schFn M.p) r.ρ m)
def toD (r : Res l K) (M : Model l K) (j : ℕ) (x : Lim r M j) : r.iso.D M j := (1 : Wc.K₀ l r.k) ⊗ₜ[WittVector l r.k] x
structure DIso (r : Res l K) where
  k₀ : Wc.K₀ l r.k →+* K
  lifts : ∀ x : WittVector l r.k, ∃ a : OK l K, (a : K) = k₀ (algebraMap _ _ x) ∧ r.ρ a = WittVector.constantCoeff x
  e : ∀ (M : Model l K) (j : ℕ), r.iso.D M j →ₛₗ[k₀] HdR M.q j
  iso : ∀ (M : Model l K), M.Sm → ∀ j : ℕ, letI := k₀.toAlgebra
    ∃ g : K ⊗[Wc.K₀ l r.k] r.iso.D M j ≃ₗ[K] HdR M.q j, ∀ x, g (1 ⊗ₜ x) = e M j x
  nat : ∀ (M N : Model l K) (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p), M.Sm → N.Sm → ∀ (j : ℕ) (x : r.iso.D N j),
    e M j (r.iso.pull u hu j x) = pullR j (Model.genMap u hu) (Model.genMap_q u hu) (e N j x)
  cup : ∀ (M : Model l K), M.Sm → ∀ {i j n : ℕ} (h : i + j = n) (x : Lim r M i) (y : Lim r M j) (z : Lim r M n),
    LimCup r M h x y z → e M n (toD r M n z) = cupK M.q h (e M i (toD r M i x)) (e M j (toD r M j y))
  one : ∀ (M : Model l K), M.Sm → ∀ x, LimOne r M x → e M 0 (toD r M 0 x) = oneK M.q
def DIsoDR0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
  (r : Res l K), Irreducible (l : OK l K) → Nonempty (DIso r)
def DIsoDR : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
  (r : Res l K), Nonempty (DIso r)
def PhiBij : Prop := ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K]
  (r : Res l K) (M : Model l K), M.Sm → ∀ j, Function.Bijective (r.iso.φ M j)
end CrystallineSemistableComparison.Pb


