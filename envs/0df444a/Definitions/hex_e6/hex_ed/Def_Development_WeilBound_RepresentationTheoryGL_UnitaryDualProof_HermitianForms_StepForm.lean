-- Prove2me | Definitions.hex_e6.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_StepForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T07:24:11.270631+00:00
-- url     : https://prove2.me/theorems/e6edb28c-2abf-5597-8408-c97b27553d70
-- title:
--   Step Form
-- statement:
--   Definitions and structural lemmas for Step Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/StepForm.lean

import Definitions.hex_aa.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_GlCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
namespace PositivityTheory.RgUd.Form
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
def StepForm : Prop :=
  ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (m N : ℕ) (hN : m + 2 ≤ N) (V : Type) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → ∀ (s : ℝ) (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ), IsPsd B →
    Kills ψ π (m + 2) B → MirEq π (m + 1) hN s B →
    ∃ B' : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ, IsPsd B' ∧ Kills ψ π (m + 1) B' ∧
      (∀ v, B' v v = 0 → v ∈ twKer π (derUnip k N (m + 1)) (lvlChar k ψ N (m + 1)) ⊔ LinearMap.ker B) ∧
      MirEq π m (by omega) (s + 1) B' ∧
      (∀ K : Subgroup (GL (Fin (m + 1)) k), IsOpen (K : Set (GL (Fin (m + 1)) k)) → ∃ C : ℝ, ∀ v,
        (∀ g ∈ K, π (blkAt k (m + 1) N (by omega) g) v = v) → (B' v v).re ≤ C * (B v v).re) ∧
      ∀ z : kˣ, nabs k z < 1 → ∀ v, Summable fun i : ℕ =>
        nabs k z ^ (-((i : ℝ) * (m + 1) * s)) *
          (B' (π (scalAt k (m + 1) N (by omega) (z ^ i)) v) (π (scalAt k (m + 1) N (by omega) (z ^ i)) v)).re
def AsmForm : Prop := StepForm k → PositivityTheory.RgUd.BesselSum k
end PositivityTheory.RgUd.Form


