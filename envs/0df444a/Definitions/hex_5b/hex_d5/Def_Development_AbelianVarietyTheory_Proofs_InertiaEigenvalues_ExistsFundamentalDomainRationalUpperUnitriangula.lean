-- Prove2me | Definitions.hex_5b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainRationalUpperUnitriangula
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFundamentalDomainRationalUpperUnitriangula
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:24:52.438756+00:00
-- url     : https://prove2.me/theorems/5bd50d73-ac72-5cbc-9d97-b030b7111bef
-- title:
--   Exists Fundamental Domain Rational Upper Unitriangula
-- statement:
--   Definitions and structural lemmas for Exists Fundamental Domain Rational Upper Unitriangula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFundamentalDomainRationalUpperUnitriangula.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_f6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUniqueRatUnitriangularMulEntriesMemFundameStatement
import Definitions.hex_f6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactAdelicUnitriangularEntriesMemCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
noncomputable section
namespace GlobalTheory.CellDec
def unipFund (E : Type) [Field E] [NumberField E] (n : ℕ) : Set (NA E n) :=
  {u | ∀ i j : Fin n, i < j → ((u : GA E n) : Matrix (Fin n) (Fin n) (Ad E)) i j ∈ GroundTheory.Global.fundamentalSet E}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
end GlobalTheory.CellDec


