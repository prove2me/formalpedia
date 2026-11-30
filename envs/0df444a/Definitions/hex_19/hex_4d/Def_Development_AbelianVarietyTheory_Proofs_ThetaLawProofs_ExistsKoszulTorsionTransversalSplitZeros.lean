-- Prove2me | Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZeros
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZeros
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:26:13.431495+00:00
-- url     : https://prove2.me/theorems/194d7f97-83bc-526f-83d3-0fd37838b486
-- title:
--   Exists Koszul Torsion Transversal Split Zeros
-- statement:
--   Definitions and structural lemmas for Exists Koszul Torsion Transversal Split Zeros, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsKoszulTorsionTransversalSplitZeros.lean

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIsUnitField
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_AlternatingSumChooseMulSubPow
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulSectionsExactAlgClosedPolarisedAVStatement
import Definitions.hex_5f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_JacNeZeroIffSpanEqMaximalIdeal
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
namespace GlobalTheory.KeyKa.KoszulEx
section Alg
def Ex {K Ix : Type} [CommRing K] [Fintype Ix] (D : Matrix Ix Ix K) : Prop :=
  ∀ v, D.mulVec v = 0 → ∃ w, D.mulVec w = v
variable {K : Type} [CommRing K] {g d : ℕ} {N : ℕ → ℕ}
def Resolves (m : Fin g → ∀ j j', Matrix (Fin (N j)) (Fin (N j')) K) (ev : Matrix (Fin d) (Fin (N 0)) K) : Prop :=
  (∀ v : KIx g 0 N → K, (kosD m (fun _ => 0)).mulVec v = 0 →
    ∃ w, ∀ p, p.1 ≠ ∅ → v (.inl p) = (kosD (d := 0) m (fun _ => 0)).mulVec w (.inl p)) ∧
  (∀ t, ∃ c, ev.mulVec c = t) ∧
  ∀ c, ev.mulVec c = 0 → ∃ w : Fin g → Fin (N 1) → K, c = ∑ i, (m i 0 1).mulVec (w i)
theorem Resolves.cast {g' : ℕ} (hg : g' = g) (M : ℕ → ℕ)
    (m : Fin g → ∀ j j', Matrix (Fin (M j ^ g)) (Fin (M j' ^ g)) K) (ev : Matrix (Fin d) (Fin (M 0 ^ g)) K)
    (h : Resolves (N := fun j => M j ^ g')
      (fun i j j' k k' => m (i.cast hg) j j' (k.cast (congrArg (M j ^ ·) hg)) (k'.cast (congrArg (M j' ^ ·) hg)))
      (fun a k => ev a (k.cast (congrArg (M 0 ^ ·) hg)))) : Resolves (N := fun j => M j ^ g) m ev := by
  subst hg
  exact h
end Alg
section Geo
def comb {R : Type} [CommRing R] {X : Scheme.{0}} (p : X ⟶ Sp R) {L : LB X} {S : Type}
    [Fintype S] (a : S → R) (s : S → L.Sec) : L.Sec where
  f j := ∑ i, AbLaw.cst p (L.U j) (a i) * (s i).f j
  compat j k := by
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, rs_cst, rs_cst, (s i).compat j k]
    ring
variable {R : Type} [CommRing R]
end Geo
section Main
end Main
end GlobalTheory.KeyKa.KoszulEx
end


