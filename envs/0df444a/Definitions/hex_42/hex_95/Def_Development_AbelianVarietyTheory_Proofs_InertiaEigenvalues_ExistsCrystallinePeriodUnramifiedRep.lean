-- Prove2me | Definitions.hex_42.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallinePeriodUnramifiedRep
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:28:32.605196+00:00
-- url     : https://prove2.me/theorems/42953429-61f1-5c9b-b7d2-490026ffcb4a
-- title:
--   Exists Crystalline Period Unramified Rep
-- statement:
--   Definitions and structural lemmas for Exists Crystalline Period Unramified Rep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCrystallinePeriodUnramifiedRep.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormSubLtOneOfFix
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLiftsOfNormLeOne
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowMulMemLatIff
import Definitions.hex_85.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_ProdOneSubPrimitiveRoots
import Theorems.hex_24.hex_09.Thm_GlobalTheory_ExpImage_Lifts_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Topology
namespace GlobalTheory.UnrPer
open GlobalTheory.UnramifiedCrys
section Abstract
variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] {R : Type} [CommRing R] [IsDomain R] [CharP R p]
  [PerfectRing R p] (ρ : G →* (R ≃+* R)) {n : Type} [Fintype n] [DecidableEq n]
def act (g : G) : Matrix n n (WittVector p R) →+* Matrix n n (WittVector p R) :=
  (WittVector.map (ρ g).toRingHom).mapMatrix
variable (p) in

def Dv (N : ℕ) (M : Matrix n n (WittVector p R)) : Prop := ∀ i j, (p : WittVector p R) ^ N ∣ M i j
variable (p) in

def Jset : Set G := {g : G | ∀ m, 0 < m → g ∈ fixer ρ p m}
end Abstract
end GlobalTheory.UnrPer
namespace GlobalTheory.UnrPer
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.UnramifiedCrys
variable {l : ℕ} [hl : Fact l.Prime]
end GlobalTheory.UnrPer
namespace GlobalTheory.UnrPer
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.UnramifiedCrys
open scoped Formalism.Per
end GlobalTheory.UnrPer


