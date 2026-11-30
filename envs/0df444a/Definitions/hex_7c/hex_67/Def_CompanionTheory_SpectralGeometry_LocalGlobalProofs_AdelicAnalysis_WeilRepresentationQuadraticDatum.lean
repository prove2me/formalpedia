-- Prove2me | Definitions.hex_7c.hex_67.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WeilRepresentationQuadraticDatum
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:07.340554+00:00
-- url     : https://prove2.me/theorems/7c67b3c1-0072-57f9-9766-03e27fb95e4a
-- title:
--   Weil Representation Quadratic Datum
-- statement:
--   Definitions and structural lemmas for Weil Representation Quadratic Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/WeilRepresentationQuadraticDatum.lean

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_99.hex_2a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacterStatement
import Definitions.hex_01.hex_40.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicHaarMeasureLinearChangeStatement
import Definitions.hex_a4.hex_9d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesSelfDualStatement
import Definitions.hex_5b.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AnnihilatorOfAnnihilatorLeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.Core.SelfDual
def OhR (F : Type) [Field F] [NumberField F] : Subring (A F) where
  carrier := Oh F
  mul_mem' := fun {_ _} ha hb v => mul_mem (ha v) (hb v)
  one_mem' := fun _ => one_mem _
  add_mem' := fun {_ _} ha hb v => add_mem (ha v) (hb v)
  zero_mem' := fun _ => zero_mem _
  neg_mem' := fun {_} ha v => neg_mem (ha v)
variable {F : Type} [Field F] [NumberField F] {ι : Type}
def LL (ι : Type) (c : F) : AddSubgroup (ι → A F) where
  carrier := {x | ∀ i, algebraMap F (A F) c⁻¹ * x i ∈ Oh F}
  add_mem' := fun {a b} ha hb i => by
    have h : _ ∈ OhR F := (OhR F).add_mem (ha i) (hb i)
    rw [Pi.add_apply, mul_add]
    exact h
  zero_mem' := fun i => by
    rw [Pi.zero_apply, mul_zero]
    exact (OhR F).zero_mem
  neg_mem' := fun {a} ha i => by
    rw [Pi.neg_apply, mul_neg]
    exact (OhR F).neg_mem (ha i)
variable [Fintype ι] [DecidableEq ι]
def Gs (g : Matrix ι ι F) (S : Set (A F)) : Set (ι → A F) :=
  (fun x => Bf g *ᵥ x) '' Set.univ.pi fun _ => S
section Measure
variable [MeasurableSpace (A F)] [BorelSpace (A F)]
end Measure
section Main
variable [MeasurableSpace (A F)] [BorelSpace (A F)]
end Main
end GlobalTheory.CompanionTheory.SW.Core.SelfDual


