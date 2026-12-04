-- Prove2me | Definitions.hex_e4.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupListRepresentativeOfForms
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T17:56:05.973268+00:00
-- url     : https://prove2.me/theorems/e44e6426-8e24-56cb-8637-72251f968828
-- title:
--   Cup List Representative Of Forms
-- statement:
--   Definitions and structural lemmas for Cup List Representative Of Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CupListRepresentativeOfForms.lean

import Mathlib
import Definitions.hex_c5.hex_99.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocDefs
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_86.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RepUnique
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb GlobalTheory.CompanionTheory.ConeLocal
open GlobalTheory.CatH (face toLast)
noncomputable section
namespace GlobalTheory.CompanionTheory.CupRep
open GlobalTheory.CompanionTheory.CocProd
section Filt
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
abbrev vl {k : ℕ} (f : CH.Cn (CH.modF A) k) (s : ComposableArrows C k) : A.obj (s.obj (Fin.last k)) := f s
def FC (a : IdF A) (k : ℕ) : AddSubgroup (CH.Cn (CH.modF A) k) where
  carrier := {f | ∀ s, vl f s ∈ a.S (s.obj (Fin.last k))}
  add_mem' := fun {f g} hf hg s => (a.S _).add_mem (hf s) (hg s)
  zero_mem' := fun s => (a.S _).zero_mem
  neg_mem' := fun {f} hf s => (a.S _).neg_mem (hf s)
def IsBd (Fil : ℤ → IdF A) : ∀ m : ℕ, CH.Cn (CH.modF A) m → Prop
  | 0, g => g = 0
  | n + 1, g => ∃ H : CH.Cn (CH.modF A) n, H ∈ FC (Fil ((n + 1 : ℕ) : ℤ)) n ∧ g = CH.d (CH.modF A) n H
end Filt
section Fr
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} {Fil : ℤ → IdF Φ.A} {d : ℕ}
  (E : Frame Φ d) (σ : ∀ T : C, E.D ⟶ T)
def fc {j : ℕ} (I : Fin j → Fin d) (x : Φ.A.obj E.D) : CH.Cn (CH.modF Φ.A) j := fun s => E.form σ I x s
def h0 (h : ∀ T : C, Φ.A.obj T) : CH.Cn (CH.modF Φ.A) 0 := fun s => h (s.obj (Fin.last 0))
end Fr
end GlobalTheory.CompanionTheory.CupRep


