-- Prove2me | Definitions.hex_58.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoDMk
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_QuoDMk
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:23:52.717774+00:00
-- url     : https://prove2.me/theorems/58ccc61b-ae62-5c88-9cad-c9c7d3acfb6e
-- title:
--   Quo DMk
-- statement:
--   Definitions and structural lemmas for Quo DMk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/LocalSystemQuotients/QuoDMk.lean

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace CrystallineSemistableComparison.Ls
variable {W : Type} [CommRing W]
abbrev lpow (l : ℕ) (M : Type 1) [AddCommGroup M] [Module W M] (n : ℕ) : Submodule W M :=
  LinearMap.range (((l : W) ^ n) • LinearMap.id : M →ₗ[W] M)
def quo (l : ℕ) (K : Cx.{1} W) (n : ℕ) : Cx.{1} W where
  X i := K.X i ⧸ lpow l (K.X i) n
  d i := Submodule.mapQ _ _ (K.d i) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨K.d i y, by simp⟩)
  dd i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    simp [Submodule.mapQ_apply, K.dd]
def red (l : ℕ) (K : Cx.{1} W) (n : ℕ) : Cx.Hom (quo l K (n + 1)) (quo l K n) (RingHom.id W) where
  f i := Submodule.mapQ _ _ LinearMap.id (by
    rintro _ ⟨y, rfl⟩
    exact ⟨(l : W) • y, by simp [pow_succ, mul_smul, smul_comm ((l : W) ^ n) (l : W) y]⟩)
  comm i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
def qsys (l : ℕ) (K : Cx.{1} W) (j : ℕ) : Sys.{1} W where
  M n := (quo l K n).H j
  r n := (red l K n).mapH j
def redg (l : ℕ) (K : Cx.{1} W) {b c : ℕ} (h : b ≤ c) : Cx.Hom (quo l K c) (quo l K b) (RingHom.id W) where
  f i := Submodule.mapQ _ _ LinearMap.id (by
    rintro _ ⟨y, rfl⟩
    exact ⟨((l : W) ^ (c - b)) • y, by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add, Nat.add_sub_cancel' h]⟩)
  comm i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
def nug (l : ℕ) (K : Cx.{1} W) {a c : ℕ} (h : a ≤ c) : Cx.Hom (quo l K a) (quo l K c) (RingHom.id W) where
  f i := Submodule.mapQ _ _ (((l : W) ^ (c - a)) • LinearMap.id) (by
    rintro _ ⟨y, rfl⟩
    exact ⟨y, by simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_add, Nat.sub_add_cancel h]⟩)
  comm i x := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg Submodule.Quotient.mk ((K.d i).map_smul _ x)
def rhoH (l : ℕ) (K : Cx.{1} W) (j c b : ℕ) : (qsys l K j).M c →ₗ[W] (qsys l K j).M b :=
  if h : b ≤ c then (redg l K h).mapH j else 0
def nuH (l : ℕ) (K : Cx.{1} W) (j a c : ℕ) : (qsys l K j).M a →ₗ[W] (qsys l K j).M c :=
  if h : a ≤ c then (nug l K h).mapH j else 0
def TF (l : ℕ) (K : Cx.{1} W) : Prop := ∀ i (x : K.X i), (l : W) • x = 0 → x = 0
end CrystallineSemistableComparison.Ls
end


