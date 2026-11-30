-- Prove2me | Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:44:19.842644+00:00
-- url     : https://prove2.me/theorems/30dc16be-b32f-460c-a90d-e781216f5edb
-- title:
--   Exists Valuation Subring Gauss Modular Function
-- statement:
--   Definitions and structural lemmas for Exists Valuation Subring Gauss Modular Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsValuationSubringGaussModularFunction.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub


set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
namespace GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω)
def incH : HahnSeries ℚ V →+* HahnSeries ℚ Ω where
  toFun x := x.map V.subtype
  map_one' := HahnSeries.map_one V.subtype.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul V.subtype.toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero V.subtype.toZeroHom
  map_add' _ _ := HahnSeries.map_add V.subtype.toAddMonoidHom
def redH : HahnSeries ℚ V →+* HahnSeries ℚ (IsLocalRing.ResidueField V) where
  toFun x := x.map (IsLocalRing.residue V)
  map_one' := HahnSeries.map_one (IsLocalRing.residue V).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (IsLocalRing.residue V).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (IsLocalRing.residue V).toZeroHom
  map_add' _ _ := HahnSeries.map_add (IsLocalRing.residue V).toAddMonoidHom
lemma incH_coeff (x : HahnSeries ℚ V) (r : ℚ) : (incH V x).coeff r = (x.coeff r : Ω) := rfl
lemma incH_injective : Function.Injective (incH V) := by
  intro x y h
  ext r
  have := congrArg (fun z => z.coeff r) h
  simp only [incH_coeff] at this
  exact this
lemma mem_range_incH (x : HahnSeries ℚ Ω) : x ∈ (incH V).range ↔ ∀ r, x.coeff r ∈ V := by
  constructor
  · rintro ⟨y, rfl⟩ r
    exact (y.coeff r).2
  · intro h
    refine ⟨⟨fun r => ⟨x.coeff r, h r⟩, x.isPWO_support.mono ?_⟩, ?_⟩
    · intro r hr
      rw [HahnSeries.mem_support]
      intro h0
      exact hr (Subtype.ext h0)
    · ext r
      rfl
variable {K : Type} [Field K] [Algebra Ω K] (e : K →ₐ[Ω] HahnSeries ℚ Ω)
def intA : Subring K := (incH V).range.comap e.toRingHom
lemma mem_intA (f : K) : f ∈ intA V e ↔ ∀ r, (e f).coeff r ∈ V := by
  rw [intA, Subring.mem_comap]
  exact mem_range_incH V (e f)
def eqvH : HahnSeries ℚ V ≃+* (incH V).range :=
  RingEquiv.ofBijective (incH V).rangeRestrict
    ⟨fun x y h => incH_injective V (congrArg Subtype.val h), (incH V).rangeRestrict_surjective⟩
def redA : intA V e →+* HahnSeries ℚ (IsLocalRing.ResidueField V) :=
  (redH V).comp ((eqvH V).symm.toRingHom.comp
    (e.toRingHom.restrict (intA V e) (incH V).range (fun _ hx => hx)))
end GlobalTheory.KZ.GaussDom
namespace GlobalTheory.KZ.GaussDom
lemma algS {k : Type} [Field k] (c : k) :
    algebraMap k (HahnSeries ℚ k) c = HahnSeries.single (0 : ℚ) c := by
  rw [HahnSeries.algebraMap_apply']; simp
end GlobalTheory.KZ.GaussDom
namespace GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {K : Type} [Field K] [Algebra Ω K]
  (e : K →ₐ[Ω] HahnSeries ℚ Ω)
lemma coeff_const (c : Ω) (r : ℚ) : (e (algebraMap Ω K c)).coeff r = if r = 0 then c else 0 := by
  rw [e.commutes, algS, HahnSeries.coeff_single]
  split_ifs <;> rfl
lemma const_mem (c : Ω) (hc : c ∈ V) : algebraMap Ω K c ∈ intA V e := by
  rw [mem_intA]
  intro r
  rw [coeff_const]
  split_ifs
  exacts [hc, V.zero_mem]
end GlobalTheory.KZ.GaussDom
namespace GlobalTheory.KZ
end GlobalTheory.KZ


