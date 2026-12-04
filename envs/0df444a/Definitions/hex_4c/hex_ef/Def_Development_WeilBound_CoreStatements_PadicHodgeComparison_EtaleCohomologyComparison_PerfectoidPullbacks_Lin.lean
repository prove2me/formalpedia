-- Prove2me | Definitions.hex_4c.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Lin
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Lin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:02:55.737514+00:00
-- url     : https://prove2.me/theorems/4ceffac3-2ac4-57b9-ae37-7a771756f30c
-- title:
--   Lin
-- statement:
--   Definitions and structural lemmas for Lin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/Lin.lean

import Mathlib
import Definitions.hex_3f.hex_92.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_DatPull
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
structure KapL (Amp : ∀ M : Model l K, E.LineData M.X → Prop) where
  κ : ∀ {M : Model l K} (a : (dat Amp).Ch M) (j : ℕ), ((dat Amp).H a).N j →+ (Module.Dual K (HdR M.q j) →+ (per l K).B)
  lin : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ (j : ℕ) (c : (per l K).A) (x : ((dat Amp).H a).N j)
    (φ : Module.Dual K (HdR M.q j)), κ a j (c • x) φ = (per l K).i c * κ a j x φ
  lin' : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ (j : ℕ) (k : K) (x : ((dat Amp).H a).N j)
    (φ : Module.Dual K (HdR M.q j)), κ a j x (k • φ) = (per l K).o k * κ a j x φ
  act : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ (j : ℕ) (σ : K.fixingSubgroup) (x : ((dat Amp).H a).N j)
    (φ : Module.Dual K (HdR M.q j)), κ a j (((dat Amp).H a).act j σ x) φ = (per l K).σ σ (κ a j x φ)
  nat : ∀ {M N : Model l K} {u : M.X ⟶ N.X} {hu : u ≫ N.p = M.p} {a : (dat Amp).Ch M} {b : (dat Amp).Ch N}
    (m : (dat Amp).Mo u hu a b), M.Sm → N.Sm → ∀ (j : ℕ) (x : ((dat Amp).H b).N j) (φ : Module.Dual K (HdR M.q j)),
    κ a j ((dat Amp).pullH m j x) φ = κ b j x (φ ∘ₗ pullR j (Model.genMap u hu) (Model.genMap_q u hu))
  fil : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ (j n r : ℕ) (x : ((dat Amp).H a).N j)
    (φ : Module.Dual K (HdR M.q j)), (dat Amp).fil a j n x → (∀ h ∈ FilR M.q j (r + 1), φ h = 0) →
    ∃ y ∈ (per l K).P, (per l K).tB ^ r * κ a j x φ = (per l K).tB ^ n * y
  cup : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ {i j : ℕ} (x : ((dat Amp).H a).N i) (y : ((dat Amp).H a).N j)
    (z : ((dat Amp).H a).N (i + j)), ((dat Amp).H a).cup x y z →
    ∀ {m m' : ℕ} (b : Module.Basis (Fin m) K (HdR M.q i)) (b' : Module.Basis (Fin m') K (HdR M.q j))
      (φ : Module.Dual K (HdR M.q (i + j))),
      κ a (i + j) z φ = ∑ s, ∑ s', κ a i x (b.coord s) * κ a j y (b'.coord s') * (per l K).o (φ (cupK M.q rfl (b s) (b' s')))
  one : ∀ {M : Model l K} (a : (dat Amp).Ch M), M.Sm → ∀ x : ((dat Amp).H a).N 0, ((dat Amp).H a).one x →
    ∀ φ : Module.Dual K (HdR M.q 0), κ a 0 x φ = (per l K).o (φ (oneK M.q))
end CrystallineSemistableComparison.Pb


