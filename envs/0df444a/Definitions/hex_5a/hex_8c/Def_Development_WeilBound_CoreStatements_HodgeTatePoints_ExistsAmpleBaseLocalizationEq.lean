-- Prove2me | Definitions.hex_5a.hex_8c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsAmpleBaseLocalizationEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:07:54.008876+00:00
-- url     : https://prove2.me/theorems/5a8c9741-3d3d-5100-9148-4bc2ae0c9912
-- title:
--   Exists Ample Base Localization Eq
-- statement:
--   Definitions and structural lemmas for Exists Ample Base Localization Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsAmpleBaseLocalizationEq.lean

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f


set_option autoImplicit false
namespace PositivityTheory.HtPt.KtwS.SectionsOverLocalization
open GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
section LocRings
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
theorem coe_ne_zero_of_not_mem_ideal {A : Subalgebra S Ω} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : Ω) ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext h]
  exact p.zero_mem
theorem mem_locIn_iff (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] (z : Ω) :
    z ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p ↔ ∃ a b : A, b ∉ p ∧ z = a / b := by
  have h1 : (1 : A) ∉ p := fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  constructor
  · intro hz
    let R : Subring Ω :=
      { carrier := {z | ∃ a b : A, b ∉ p ∧ z = a / b}
        mul_mem' := by
          rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
          exact ⟨a * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', by
            simp only [Subalgebra.coe_mul]; rw [div_mul_div_comm]⟩
        one_mem' := ⟨1, 1, h1, by simp⟩
        add_mem' := by
          rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
          exact ⟨a * b' + b * a', b * b', fun h => (hp.mem_or_mem h).elim hb hb', by
            simp only [Subalgebra.coe_mul, Subalgebra.coe_add]
            rw [div_add_div _ _ (coe_ne_zero_of_not_mem_ideal hb) (coe_ne_zero_of_not_mem_ideal hb')]⟩
        zero_mem' := ⟨0, 1, h1, by simp⟩
        neg_mem' := by
          rintro _ ⟨a, b, hb, rfl⟩
          exact ⟨-a, b, hb, by simp [neg_div]⟩ }
    have hle : IndefiniteRowSideFullHecke.Kleiman2.locIn A p ≤ R := Subring.closure_le.mpr fun z hz => hz
    exact hle hz
  · rintro ⟨a, b, hb, rfl⟩
    exact Subring.subset_closure ⟨a, b, hb, rfl⟩
theorem le_locIn (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] {a : Ω} (ha : a ∈ A) :
    a ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p :=
  (mem_locIn_iff A p a).mpr ⟨⟨a, ha⟩, 1, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
def locAlg (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] : Subalgebra S Ω :=
  { (IndefiniteRowSideFullHecke.Kleiman2.locIn A p).toSubsemiring with
    algebraMap_mem' := fun r => le_locIn A p (A.algebraMap_mem r) }
def locMax (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] : Ideal (locAlg A p) where
  carrier := {z | ∃ a b : A, a ∈ p ∧ b ∉ p ∧ (z : Ω) = a / b}
  add_mem' := by
    rintro z z' ⟨a, b, ha, hb, hz⟩ ⟨a', b', ha', hb', hz'⟩
    refine ⟨a * b' + b * a', b * b', p.add_mem (p.mul_mem_right _ ha) (p.mul_mem_left _ ha'),
      fun h => (hp.mem_or_mem h).elim hb hb', ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul]
    rw [hz, hz', div_add_div _ _ (coe_ne_zero_of_not_mem_ideal hb) (coe_ne_zero_of_not_mem_ideal hb')]
  zero_mem' := ⟨0, 1, p.zero_mem, fun h => hp.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩
  smul_mem' := by
    rintro c z ⟨a, b, ha, hb, hz⟩
    obtain ⟨u, v, hv, hc⟩ := (mem_locIn_iff A p c).mp c.2
    refine ⟨u * a, v * b, p.mul_mem_left _ ha, fun h => (hp.mem_or_mem h).elim hv hb, ?_⟩
    simp only [smul_eq_mul, Subalgebra.coe_mul]
    rw [hz, hc, div_mul_div_comm]
theorem locMax_isPrime (A : Subalgebra S Ω) (p : Ideal A) [hp : p.IsPrime] : (locMax A p).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    rintro ⟨a, b, ha, hb, h1⟩
    have hb0 := coe_ne_zero_of_not_mem_ideal hb
    have hab : (a : Ω) = b := by
      rw [eq_div_iff hb0] at h1
      simpa using h1.symm
    exact hb (by rw [show b = a from Subtype.ext hab.symm]; exact ha)
  · rintro z z' ⟨a, b, ha, hb, hzz⟩
    obtain ⟨u, v, hv, hz⟩ := (mem_locIn_iff A p z).mp z.2
    obtain ⟨u', v', hv', hz'⟩ := (mem_locIn_iff A p z').mp z'.2
    have hv0 := coe_ne_zero_of_not_mem_ideal hv
    have hv0' := coe_ne_zero_of_not_mem_ideal hv'
    have hb0 := coe_ne_zero_of_not_mem_ideal hb
    have key : u * u' * b = a * (v * v') := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul] at hzz ⊢
      rw [hz, hz', div_mul_div_comm, div_eq_div_iff (mul_ne_zero hv0 hv0') hb0] at hzz
      rw [hzz]
    have hmem : u * u' * b ∈ p := by rw [key]; exact p.mul_mem_right _ ha
    rcases hp.mem_or_mem hmem with h | h
    · rcases hp.mem_or_mem h with h | h
      · exact Or.inl ⟨u, v, h, hv, hz⟩
      · exact Or.inr ⟨u', v', h, hv', hz'⟩
    · exact absurd h hb
instance (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] : (locMax A p).IsPrime := locMax_isPrime A p
end LocRings
section Forward
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
end Forward
section Backward
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
end Backward
section Zero
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}
end Zero
end
end PositivityTheory.HtPt.KtwS.SectionsOverLocalization


