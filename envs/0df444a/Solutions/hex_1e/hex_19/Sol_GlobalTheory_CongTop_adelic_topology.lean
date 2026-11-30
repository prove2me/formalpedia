-- Prove2me | solution 1 for GlobalTheory.CongTop.adelic_topology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:02:19.084823+00:00
-- url     : https://prove2.me/submissions/fe81119b-2cf7-4e3f-839c-b753909c90a4

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Theorems.hex_01.hex_23.Thm_GlobalTheory_CongTop_conj_mem_cong
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_CongTop_properties
import Theorems.hex_38.hex_8f.Thm_GlobalTheory_CongTop_exists_topology
import Theorems.hex_bc.hex_8a.Thm_GlobalTheory_CongTop_isUnit_levelafC
import Theorems.hex_c7.hex_e1.Thm_Formalism_UG_P_adelstabL_lower
import Theorems.hex_69.hex_9d.Thm_Formalism_UG_P_adelstabL_upper


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
namespace GlobalTheory.CongTop
theorem _root_.solution : ∀ I : AutInst, T2Space I.Gf ∧ LocallyCompactSpace I.Gf ∧ SecondCountableTopology I.Gf ∧ IsCompact I.Kset ∧ IsOpen I.Kset ∧ (∃ K : Subgroup I.Gf, (K : Set I.Gf) = I.Kset) ∧ ∀ g : ℕ, 1 ≤ g → IsOpen (I.Kg g) ∧ (∃ K : Subgroup I.Gf, (K : Set I.Gf) = I.Kg g) ∧ ∀ k ∈ I.Kset, ∀ x ∈ I.Kg g, k * x * k⁻¹ ∈ I.Kg g := by
  intro I
  obtain ⟨t, hr, h2, hsc, ho, hc, hσ, h0⟩ := exists_topology I.F I.E I.cm.sig
  have hL : I.Lf = Formalism.UG.latS (F := I.F) (Af I.F) (IntAf I.F I.E) I.L := by
    unfold AutInst.Lf lamAf Formalism.UG.latS
    rw [Set.image_eq_range]
    rfl
  obtain ⟨c, hc0, hlow⟩ := Formalism.UG.P.adelstabL_lower (F := I.F) I.L I.L_span
  obtain ⟨d, hd0, hup⟩ := Formalism.UG.P.adelstabL_upper (F := I.F) I.L (Module.Finite.iff_fg.2 I.L_fg)
  rw [← hL] at hlow hup
  have hun : ∀ g : ℕ, 1 ≤ g → IsUnit (g : I.E ⊗[I.F] Af I.F) := fun g hg => by
    have : (g : I.E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have := this.isUnit.map (Formalism.UG.inclE (F := I.F) (Af I.F))
    rwa [map_natCast] at this
  obtain ⟨a1, a2, a3, a4, a5⟩ := properties (IntAf I.F I.E) ho hc I.Lf _ _ (isUnit_levelafC I.F I.E hc0)
    (isUnit_levelafC I.F I.E hd0) hlow hup hun h0 _ hσ (I.J.map (Formalism.UG.inclE (F := I.F) (Af I.F)))
    (t := I.topf) (ht := I.topf_group) I.topf_open I.topf_basis
  exact ⟨a1, a2, a3, a4, a5, ⟨(Formalism.UG.stabGL I.Lf).subgroupOf _, rfl⟩, fun g hg => ⟨I.topf_open g hg,
      ⟨(cong I.Lf (g : I.E ⊗[I.F] Af I.F)).subgroupOf _, rfl⟩, fun k hk x hx =>
      conj_mem_cong (Λ := I.Lf) (a := (g : I.E ⊗[I.F] Af I.F)) hk hx⟩⟩
end GlobalTheory.CongTop
