-- Prove2me | Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:26:08.718603+00:00
-- url     : https://prove2.me/theorems/819fab33-2a8d-4818-8dd3-4b843c29994d
-- title:
--   Finrank Max Unramified Subfield Padic Fin Ext Pos
-- statement:
--   Definitions and structural lemmas for Finrank Max Unramified Subfield Padic Fin Ext Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HubLoc
section A
open Formalism Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
def SqrtKur (l : ℕ) [Fact l.Prime] : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → p ≠ l → ∀ y : Formalism.BasicNotions.Loc.Om l, y ^ 2 = -(p : Formalism.BasicNotions.Loc.Om l) → y ∈ Formalism.BasicNotions.Loc.MaximalUnramifiedExtension l
section Local
open Formalism.BasicNotions.Loc Polynomial
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
def thL (p : ℕ) : H.E := H.toHostRaw.thM (ordCompl[p] H.condN)
end Local
end A
section B
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions.Loc
section Local
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
end Local
variable {D : D7}
end B
section C
open Formalism
open Formalism.WeaklyAdmissibleFiltrations Module TensorProduct Polynomial
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]
    (ρ : Representation LL G V)
local notation "μ" => mulVdR (Qp := Qp) (K := K) (BdR := BdR) (V := V) (LL := LL)
end C
section D
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module NumberField IsDedekindDomain Formalism.MainNotions
section Loc
variable {l : ℕ} [Fact l.Prime]
end Loc
def cBnum (l h t N : ℕ) : ℕ :=
  (3 + Nat.log l (2 * h)) + t * (3 + N * (4 + 2 * Nat.log l (2 * h))) + 4 * t + 3
end D
end GlobalTheory.HubLoc
end


