-- Prove2me | Definitions.hex_40.hex_ac.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GindikinKarpelevich_b751f5ace510dcb8
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:15:53.779303+00:00
-- url     : https://prove2.me/theorems/40ac450d-f515-5fca-a51a-7388241481b1
-- title:
--   Gindikin Karpelevich
-- statement:
--   Definitions and structural lemmas for Gindikin Karpelevich, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/GindikinKarpelevich.lean

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_1b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasBoundedSumsOne
import Definitions.hex_85.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBorelSphericalFunction
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_44.hex_d5.Def_Formalism_SatakeDualWeyl_StatementF
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound Formalism.UG
namespace GlobalTheory
namespace WeylCell
section Ring
variable {R : Type} [CommRing R] {n : ℕ}
def IsWeylRep (w : Equiv.Perm (Fin n)) (x : GL (Fin n) R) : Prop :=
  ∀ i j, i ≠ w j → (x : Matrix (Fin n) (Fin n) R) i j = 0
def cell (x : GL (Fin n) R) : Subgroup (GL (Fin n) R) :=
  unipB R (Fin n) ⊓ (unipBLower R (Fin n)).comap (MulAut.conj x⁻¹).toMonoidHom
variable (R) in

abbrev permRep (w : Equiv.Perm (Fin n)) : GL (Fin n) R := (Matrix.permMatrixHom (R := R)).toHomUnits w
end Ring
def cSL (Q z : ℂ) : ℂ := (1 - Q⁻¹ * z) / (1 - z)
def cSU (q z : ℂ) : ℂ := (1 - (q ^ 2)⁻¹ * z) * (1 + q⁻¹ * z) / (1 - z ^ 2)
abbrev lo {n : ℕ} (i : Fin (n / 2)) : Fin n := Fin.castLE (Nat.div_le_self n 2) i
def FormulaGL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℂˣ) (φ : GL (Fin n) k → ℂ),
    IsBorelSph k (fun i => (α i : ℂ) * (resCard k : ℂ) ^ (-(((n : ℂ) - 1 - 2 * (i.val : ℂ)) / 2))) φ →
  ∀ (w : Equiv.Perm (Fin n)) (x : GL (Fin n) k), x ∈ KO k (Fin n) → IsWeylRep w x →
    (∀ i j, i < j → w j < w i → ‖(α i : ℂ) / α j‖ < 1) →
  ∀ [MeasurableSpace (cell x)] [BorelSpace (cell x)] (μ : Measure (cell x)) [μ.IsHaarMeasure],
    μ ((KO k (Fin n)).subgroupOf (cell x)) = 1 →
    Integrable (fun u : cell x => φ (x⁻¹ * u)) μ ∧
      ∫ u : cell x, φ (x⁻¹ * u) ∂μ =
        ∏ i, ∏ j with i < j ∧ w j < w i, cSL (resCard k) ((α i : ℂ) / α j)
section Unitary
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
def cellU {σ : L →+* L} {n : ℕ} (x : GU σ n) : Subgroup (GU σ n) :=
  (cell (x : GL (Fin n) L)).subgroupOf (GU σ n)
def FormulaU (σ : L →+* L) (q : ℕ) : Prop :=
  ∀ (n : ℕ) (α : Fin (n / 2) → ℂˣ) (φ : GU σ n → ℂ), IsSphericalU q (fun i => (α i : ℂ)) φ → φ 1 = 1 →
  ∀ (w : Equiv.Perm (Fin n)) (x : GU σ n), x ∈ KU σ n → IsWeylRep w (x : GL (Fin n) L) →
    (∀ i j, i < j → w (lo j) < w (lo i) → ‖(α i : ℂ) / α j‖ < 1) →
    (∀ i j, i < j → w (lo j).rev < w (lo i) → ‖(α i : ℂ) * α j‖ < 1) →
    (∀ i, w (lo i).rev < w (lo i) → ‖(α i : ℂ)‖ < 1) →
  ∀ [MeasurableSpace (cellU x)] [BorelSpace (cellU x)] (μ : Measure (cellU x)) [μ.IsHaarMeasure],
    μ ((KU σ n).subgroupOf (cellU x)) = 1 →
    Integrable (fun u : cellU x => φ (x⁻¹ * u)) μ ∧
      ∫ u : cellU x, φ (x⁻¹ * u) ∂μ =
        (∏ i, ∏ j with i < j ∧ w (lo j) < w (lo i), cSL ((q : ℂ) ^ 2) ((α i : ℂ) / α j)) *
        (∏ i, ∏ j with i < j ∧ w (lo j).rev < w (lo i), cSL ((q : ℂ) ^ 2) ((α i : ℂ) * α j)) *
        ∏ i with w (lo i).rev < w (lo i), if Even n then cSL q (α i) else cSU q (α i)
end Unitary
end WeylCell
namespace Published
open WeylCell
def GindikinKarpelevich : Prop :=
  (∀ (k : Type) [Field k] [CharZero k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    FormulaGL k) ∧
  ∀ (L : Type) [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L)
    (q : ℕ), IsUnramInv ϖ σ q → FormulaU σ q
end Published
namespace WeylCell
end WeylCell
end GlobalTheory
end


