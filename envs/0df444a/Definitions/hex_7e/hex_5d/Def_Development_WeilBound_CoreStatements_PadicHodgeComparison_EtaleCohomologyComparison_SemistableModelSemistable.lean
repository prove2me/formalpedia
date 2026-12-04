-- Prove2me | Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T14:05:57.695482+00:00
-- url     : https://prove2.me/theorems/7e5d5131-ff58-5a4b-a65c-35bc28883c4f
-- title:
--   Semistable Model Semistable
-- statement:
--   Definitions and structural lemmas for Semistable Model Semistable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/SemistableModelSemistable.lean

import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
import Definitions.hex_95.hex_e9.Def_Development_WeilBound_CoreStatements_HeckeCharacterDeRham_DeRhamHeckeResults_PotentiallySemistableDeRham_SemistableDeRhamStatement_Second
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Formalism.Per6 GroundTheory.PAdicHodge DeRhamPotentiallySemistable.DRPst GlobalTheory.LogCris
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (l) in

def Bcr : Subring (BdR l) := Subring.closure (Set.range (iC l) ∪ {((l : BdR l))⁻¹, (tQ l)⁻¹})
def oK : K →+* BdR l := (algebraMap (BdRp l) (BdR l)).comp ((algClToBdR l).toRingHom.comp K.val.toRingHom)
set_option maxHeartbeats 1000000 in

structure Comparison (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) where
  c : ∀ (M : Model l K) (n : ℕ), M.V n →+ (Module.Dual K (HdR M.q n) →+ BdR l)
  lin : ∀ (M : Model l K) (n : ℕ) (z : ℚ_[l]) (v : M.V n) (φ : Module.Dual K (HdR M.q n)), c M n (z • v) φ = qQ l z * c M n v φ
  lin' : ∀ (M : Model l K) (n : ℕ) (k : K) (v : M.V n) (φ : Module.Dual K (HdR M.q n)), c M n v (k • φ) = oK k * c M n v φ
  fin : ∀ (M : Model l K) (n : ℕ), M.Good → FiniteDimensional ℚ_[l] (M.V n) ∧ FiniteDimensional K (HdR M.q n) ∧ ∀ x ∈ FilR M.q n (n + 1), x = 0

  equi : ∀ (M : Model l K) (n : ℕ), M.Good → ∀ (σ : K.fixingSubgroup) (v : M.V n) (φ : Module.Dual K (HdR M.q n)),
    c M n (M.act n σ v) φ = σD σ.1 (c M n v φ)

  inj : ∀ (M : Model l K) (n : ℕ), M.Good → ∀ {a : ℕ} (b : Module.Basis (Fin a) ℚ_[l] (M.V n)) (z : Fin a → BdR l),
    (∀ φ, ∑ i, z i * c M n (b i) φ = 0) → z = 0

  fil : ∀ (M : Model l K) (n : ℕ), M.Good → ∀ (r : ℕ) (v : M.V n) (φ : Module.Dual K (HdR M.q n)),
    (∀ x ∈ FilR M.q n (r + 1), φ x = 0) → ∃ y : BdRp l, tQ l ^ r * c M n v φ = algebraMap (BdRp l) (BdR l) y

  strict : ∀ (M : Model l K), M.Good → (∀ m : ℕ, Module.finrank ℚ_[l] (M.V m) = Module.finrank K (HdR M.q m)) →
    ∀ (n : ℕ) {a : ℕ} (b : Module.Basis (Fin a) ℚ_[l] (M.V n)) (z : Fin a → BdR l),
    (∀ (r : ℕ) (φ : Module.Dual K (HdR M.q n)), (∀ x ∈ FilR M.q n (r + 1), φ x = 0) →
      ∃ y : BdRp l, tQ l ^ r * ∑ i, z i * c M n (b i) φ = algebraMap (BdRp l) (BdR l) y) →
    ∀ i, ∃ y : BdRp l, z i = algebraMap (BdRp l) (BdR l) y

  nat : ∀ (M N : Model l K) (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) (n : ℕ), M.Good → N.Good →
    ∀ (v : N.V n) (φ : Module.Dual K (HdR M.q n)),
    c M n (Model.pullV u hu n v) φ = c N n v (φ ∘ₗ pullR n (Model.genMap u hu) (Model.genMap_q u hu))
def SmoothModelCrystalline : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (M : Model l K),
    M.Good → Smooth M.p → ∀ (n a : ℕ) (b : Module.Basis (Fin a) ℚ_[l] (M.V n)), IsAdm (Bcr l) K.fixingSubgroup (M.mat n b)
def SemistableModelSemistable : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K] (M : Model l K),
    M.Good → ∀ (n a : ℕ) (b : Module.Basis (Fin a) ℚ_[l] (M.V n)), IsAdm (Bst l) K.fixingSubgroup (M.mat n b)
def FilteredDeRhamComparison : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], Nonempty (Comparison l K)
def CstNarrow : Prop := SemistableModelSemistable ∧ SmoothModelCrystalline ∧ FilteredDeRhamComparison
end CrystallineSemistableComparison


