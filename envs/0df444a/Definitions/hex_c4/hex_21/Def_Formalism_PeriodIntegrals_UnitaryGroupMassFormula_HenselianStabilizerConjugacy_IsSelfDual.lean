-- Prove2me | Definitions.hex_c4.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HenselianStabilizerConjugacy_IsSelfDual
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T22:32:34.84861+00:00
-- url     : https://prove2.me/theorems/c421f844-c4f3-5adb-b604-0ddf9e888597
-- title:
--   Is Self Dual
-- statement:
--   Definitions and structural lemmas for Is Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/HenselianStabilizerConjugacy/IsSelfDual.lean

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
namespace PI.SelfDualHermitianLattices
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
section Obj
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
def IsSelfDual (H : HermSp M V) (Λ : Submodule M.L.O V) : Prop :=
  Λ.FG ∧ Submodule.span E (Λ : Set V) = ⊤ ∧ ∀ v : V, v ∈ Λ ↔ ∀ w ∈ Λ, H.h v w ∈ M.L.O
def dualSet (H : HermSp M V) (N : Submodule M.L.O V) : Set V :=
  {v | v ∈ Submodule.span E (N : Set V) ∧ ∀ w ∈ N, H.h v w ∈ M.L.O}
def dualIn (H : HermSp M V) (N : Submodule M.L.O V) : Submodule M.L.O V :=
  Submodule.span M.L.O (dualSet H N)
abbrev Mof (H : HermSp M V) {r : ℕ} (t : Term V M r) : Submodule M.L.O V := MM H t
abbrev ZZof (H : HermSp M V) {r : ℕ} (t : Term V M r) : Submodule E V := ME H t
def Sig (H : HermSp M V) {r : ℕ} (t : Term V M r) (Mh : Submodule M.L.O V) : Set (Submodule M.L.O V) :=
  {Λ | IsSelfDual H Λ ∧ Λ ⊓ (ME H t).restrictScalars M.L.O = Mh}
end Obj
end PI.SelfDualHermitianLattices


