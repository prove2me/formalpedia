-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeBern.stHecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:02:17.03031+00:00
-- url     : https://prove2.me/submissions/7f9bfa4b-de56-4b65-a1be-6c776078e83d

import Mathlib
import Definitions.hex_3c.hex_f3.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_InhabitedFinite
import Definitions.hex_75.hex_07.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeOperatorsSpanAndFaithful
import Definitions.hex_1f.hex_48.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_HeckeAlgebraStatement
import Theorems.hex_34.hex_ca.Thm_GlobalTheory_CompanionTheory_HeckeBern_q_ne
import Theorems.hex_99.hex_6d.Thm_GlobalTheory_CompanionTheory_HeckeBern_R_mul
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_CompanionTheory_HeckeBern_R_congr
import Theorems.hex_9a.hex_21.Thm_GlobalTheory_CompanionTheory_HeckeBern_R_one
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_CompanionTheory_HeckeBasis_heckeBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Rg.Fl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeBern
variable {G : Type} [Group G] {K : Subgroup G}
namespace GlobalTheory.CompanionTheory.HeckeBern
theorem _root_.solution : StHecke := by
  intro G _ K d l hp hcart
  obtain ⟨c, t, hc, ht, hdec, hmon⟩ := hcart
  obtain ⟨T, h1, h2, h3⟩ := GlobalTheory.CompanionTheory.HeckeBasis.heckeBasis G K hp
  have hcinv : ∀ i, ∀ k ∈ K, (c i)⁻¹ * k * c i ∈ K := by
    intro i k hk
    rw [hc i]
    have : c i * ((c i)⁻¹ * k * c i) * (c i)⁻¹ = k := by group
    rwa [this]
  have hmul : ∀ s ∈ Submonoid.closure (Set.range t), ∀ s' ∈ Submonoid.closure (Set.range t),
      R T hp s' * R T hp s = R T hp (s * s') := fun s hs s' hs' =>
    R_mul T hp h1 h3 (hmon s hs s' hs')
  have hcomm : ∀ i j, Commute (R T hp (t i)) (R T hp (t j)) := by
    intro i j
    have mi : t i ∈ Submonoid.closure (Set.range t) := Submonoid.subset_closure (Set.mem_range_self i)
    have mj : t j ∈ Submonoid.closure (Set.range t) := Submonoid.subset_closure (Set.mem_range_self j)
    show R T hp (t i) * R T hp (t j) = R T hp (t j) * R T hp (t i)
    rw [hmul _ mj _ mi, hmul _ mi _ mj, (ht i j).eq]
  have hadj : ∀ s ∈ Submonoid.closure (Set.range t),
      R T hp s ∈ Algebra.adjoin ℂ (Set.range (R T hp ∘ t)) := by
    intro s hs
    induction hs using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | one => rw [R_one T hp h1 h3]; exact Subalgebra.one_mem _
    | mul x y hx hy ihx ihy =>
      rw [← hmul x hx y hy]
      exact Subalgebra.mul_mem _ ihy ihx
  have hprod : ∀ i j, ∀ s ∈ Submonoid.closure (Set.range t),
      R T hp (c i * s * c j) = R T hp (c j) * R T hp s * R T hp (c i) := by
    intro i j s _
    have e1 : R T hp s * R T hp (c i) = R T hp (c i * s) := by
      refine R_mul T hp h1 h3 fun k hk => ⟨c i * k * (c i)⁻¹, (hc i k).1 hk, 1, K.one_mem, ?_⟩
      group
    have e2 : R T hp (c j) * R T hp (c i * s) = R T hp (c i * s * c j) := by
      refine R_mul T hp h1 h3 fun k hk => ⟨1, K.one_mem, (c j)⁻¹ * k * c j, hcinv j k hk, ?_⟩
      group
    rw [mul_assoc (R T hp (c j)), e1, e2]
  refine ⟨R T hp ∘ c, R T hp ∘ c, R T hp ∘ t, hcomm, ?_⟩
  rw [eq_top_iff, ← h2, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  obtain ⟨i, j, s, hs, k, hk, k', hk', rfl⟩ := hdec g
  have hT : T (k * c i * s * c j * k') = q hp (k * c i * s * c j * k') • R T hp (k * c i * s * c j * k') := by
    rw [R, smul_smul, mul_inv_cancel₀ (q_ne hp _), one_smul]
  rw [hT]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, i, R T hp s, hadj s hs, ?_⟩)
  have e : k * c i * s * c j * k' = k * (c i * s * c j) * k' := by group
  rw [e, R_congr T hp h1 h3 hk hk', hprod i j s hs]
  rfl
end GlobalTheory.CompanionTheory.HeckeBern
