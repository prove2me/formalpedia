-- Prove2me | Definitions.hex_ea.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FilteredIsoOfFilZero
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FilteredIsoOfFilZero
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:49:44.244731+00:00
-- url     : https://prove2.me/theorems/eacacbc4-bd90-4bb5-b14a-0f7442ae3f0b
-- title:
--   Filtered Iso Of Fil Zero
-- statement:
--   Definitions and structural lemmas for Filtered Iso Of Fil Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FilteredIsoOfFilZero.lean

import Mathlib
import Definitions.hex_bc.hex_e2.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DualExactSequence
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_8e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActQdRPeriodTEqCyclotomicBottom
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DeRhamCompare
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
section Generic
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL O : Type} [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL]
def charLatticeOf (hinj : Function.Injective (algebraMap O LL)) (χ : G →* LLˣ)
    (hχ : ∀ g, ∃ a : O, algebraMap O LL a = χ g) : Lattice (O := O) (charRep χ) where
  T := LinearMap.range (Algebra.linearMap O LL)
  stable := by
    rintro g _ ⟨a, rfl⟩
    obtain ⟨c, hc⟩ := hχ g
    refine ⟨c * a, ?_⟩
    change algebraMap O LL (c * a) = (χ g : LL) * algebraMap O LL a
    rw [map_mul, hc]
  fg := by
    rw [← Submodule.map_top]
    exact Module.Finite.fg_top.map _
  free := Module.Free.of_equiv (LinearEquiv.ofInjective (Algebra.linearMap O LL) hinj)
  span := by
    rw [eq_top_iff]
    intro x _
    have h : (1 : LL) ∈ Submodule.span LL (LinearMap.range (Algebra.linearMap O LL) : Set LL) :=
      Submodule.subset_span ⟨1, by simp⟩
    simpa using Submodule.smul_mem _ x h
variable [TopologicalSpace G] [TopologicalSpace LL]
def charLocLat (Qp : Type) [Field Qp] [Algebra Qp LL] [IsTopologicalRing LL]
    (hinj : Function.Injective (algebraMap O LL)) (χ : G →* LLˣ)
    (hχ : ∀ g, ∃ a : O, algebraMap O LL a = χ g) (hc : Continuous fun g => (χ g : LL)) :
    LocLat G Qp LL O where
  V := LL
  ρ := charRep χ
  cont := fun _ => hc.mul continuous_const
  L := charLatticeOf hinj χ hχ
section Whole
variable {V V' : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
  [AddCommGroup V'] [Module LL V'] [Module Qp V'] [IsScalarTower Qp LL V']
  {ρ : Representation LL G V} {ρ' : Representation LL G V'}
omit [TopologicalSpace G] [TopologicalSpace LL]
end Whole
end Generic
section At
variable (K LL : FinExt l)
def cycLat : DualExactSequence.Lat K LL :=
  charLocLat ℚ_[l] Subtype.val_injective (cycLL (P.PD K) ↥LL.1)
    (fun g => ⟨algebraMap ℤ_[l] ↥(OL LL) ⟨_, ((GlobalTheory.Cyc.cyc_basic l P.χQ P.χQ_cyc).1 g).le⟩, by
      change _ = algebraMap ℚ_[l] ↥LL.1 (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l])
      rw [P.PD_χ]
      rfl⟩)
    (by
      change Continuous fun g : ↥(GK K) =>
        algebraMap ℚ_[l] ↥LL.1 (((P.PD K).χ g : ℚ_[l]ˣ) : ℚ_[l])
      simp only [P.PD_χ]
      exact (continuous_algebraMap ℚ_[l] ↥LL.1).comp
        ((GlobalTheory.Cyc.cyc_basic l P.χQ P.χQ_cyc).2.1.comp continuous_subtype_val))
end At
end GlobalTheory.DeRhamCompare


