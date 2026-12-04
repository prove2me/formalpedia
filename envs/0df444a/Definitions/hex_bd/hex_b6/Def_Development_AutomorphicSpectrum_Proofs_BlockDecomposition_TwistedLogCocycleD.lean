-- Prove2me | Definitions.hex_bd.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedLogCocycleD
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:50:24.669368+00:00
-- url     : https://prove2.me/theorems/bdb62f9d-e5af-5bf1-a158-35a44bf7102f
-- title:
--   Twisted Log Cocycle D
-- statement:
--   Definitions and structural lemmas for Twisted Log Cocycle D, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedLogCocycleD.lean

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_b3.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeLiftRatioMemIdeal
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_38.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PderivComp1PtZeroEqZero
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res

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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Onto CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.ConeUnit
open GlobalTheory.CatH (face toLast)
namespace GlobalTheory.CompanionTheory.OntoFirstChernCocycle
variable {K : Type} [CommRing K] {Y : Scheme.{0}} {q : Y ⟶ Spec (CommRingCat.of K)}
abbrev Pt (T : Thick (smFun Y q)) : Scheme.{0} := Spec (CommRingCat.of (T.B ⧸ T.J))
abbrev gam (T : Thick (smFun Y q)) : Γ(Pt T, ⊤) →+* T.B ⧸ T.J := (Scheme.ΓSpecIso (CommRingCat.of (T.B ⧸ T.J))).hom.hom
abbrev qm {T T' : Thick (smFun Y q)} (φ : T ⟶ T') : Pt T' ⟶ Pt T :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap T'.J φ.φ φ.hle))
theorem range_sub {T : Thick (smFun Y q)} {V : Y.Opens} (h : InU V T) : Set.range (pt T) ⊆ Set.range V.ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  exact h (show x ∈ (⊤ : Scheme.Opens _) from trivial)
def lf (T : Thick (smFun Y q)) {V : Y.Opens} (h : InU V T) : Pt T ⟶ (V : Scheme.{0}) :=
  IsOpenImmersion.lift V.ι (pt T) (range_sub h)
section Fam
variable {Cc : Type 1} [Category.{0} Cc] (g : Cc ⥤ Thick (smFun Y q))
abbrev HH : Cc ⥤ CommAlgCat.{0} K := g ⋙ thA (smFun Y q)
abbrev a1 : IdF (HH g) := (thFil (smFun Y q) ((1 : ℕ) : ℤ)).res g
abbrev a2 : IdF (HH g) := (thFil (smFun Y q) (((1 : ℕ) : ℤ) + 1)).res g
variable {g} {D : E.LineData Y}
abbrev wΛ (Λ : CLiftK g D) {c c' : Cc} (φ : c ⟶ c') : ((HH g).obj c')ˣ := Λ.w φ
end Fam
def PU (q : Y ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → Y.Opens) : ObjectProperty (Thick (smFun Y q)) :=
  fun T => ∃ α, inU q (U α) T
theorem jU (q : Y ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → Y.Opens) (α : ι) : inU q (U α) ≤ PU q U :=
  fun _ h => ⟨α, h⟩
section Data
variable {D : E.LineData Y} {ι : Type} {U : ι → Y.Opens}
def Lα (Λ : CLiftK (PU q U).ι D) (α : ι) : CLiftK (inU q (U α)).ι D := Λ.precomp (ObjectProperty.ιOfLE (jU q U α))
def eA (σ : ∀ α, (U α : Scheme.{0}) ⟶ D.Y) (α : ι) (c : (inU q (U α)).FullSubcategory) : Pt c.obj ⟶ D.Y :=
  lf c.obj c.property ≫ σ α
end Data
end GlobalTheory.CompanionTheory.OntoFirstChernCocycle


