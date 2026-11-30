-- Prove2me | Definitions.hex_c7.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_GlobMeasureEqRelIndexMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:44.296974+00:00
-- url     : https://prove2.me/theorems/c7996200-2324-5dbb-9bd1-d5a0b367d635
-- title:
--   Glob Measure Eq Rel Index Mul
-- statement:
--   Definitions and structural lemmas for Glob Measure Eq Rel Index Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/GlobMeasureEqRelIndexMul.lean

import Mathlib
import Definitions.hex_9b.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_MassDataKppVolOf
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_bb.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_LatticeOfEntriesIntegral
import Definitions.hex_ce.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvariantTopologyComparison_CoordFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.MassDataKppVolLemmas
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets MeasureTheory NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Topology Filter
open scoped ENNReal TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst)
section Haar
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G]
end Haar
section Top
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
end Top
variable (I : AutInst)
def Glob_basis : Module.Basis (Fin 2) (Af I.F) (Af I.F ⊗[I.F] I.E) :=
  Algebra.TensorProduct.basis (Af I.F) (PI.InvTopW.basisE I)
abbrev Glob_m (h : HA (Af I.F) I.cm.sig I.J) : Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E) :=
  ((HA.mat (Af I.F) I.cm.sig I.J h : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) : Matrix (Fin I.n) (Fin I.n) _)
section HidaSetting
variable {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I)
def Glob_K2Sub (hK : X.LevelSubgroupCharacter) : Subgroup X.B.I.Gf where
  carrier := X.K2
  one_mem' := hK.1
  mul_mem' := fun {a c} ha hc => hK.2.1 a ha c hc
  inv_mem' := fun {a} ha => hK.2.2.1 a ha
def Glob_KppH (hK : X.LevelSubgroupCharacter) : Subgroup (HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) :=
  (Glob_K2Sub X hK).map (tfHom X.B.I hb)
end HidaSetting
end PI.MassDataKppVolLemmas


