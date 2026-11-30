-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUnit.desc_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:09.418367+00:00
-- url     : https://prove2.me/submissions/549472dc-c458-465f-9809-26162283dba3

import Mathlib
import Definitions.hex_0f.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriGlValuedDatum
import Definitions.hex_1d.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriUnipotentDatum
import Theorems.hex_4b.hex_70.Thm_GlobalTheory_CompanionTheory_IwUnit_fac_descent
import Theorems.hex_ba.hex_f0.Thm_GlobalTheory_CompanionTheory_IwUnit_mem_GU_iff
import Theorems.hex_1c.hex_1e.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_up
import Theorems.hex_fd.hex_cf.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_low
import Theorems.hex_76.hex_c5.Thm_GlobalTheory_CompanionTheory_IwUnit_theta_diag
import Theorems.hex_36.hex_fa.Thm_GlobalTheory_CompanionTheory_IwUnit_low_inf_bt
import Theorems.hex_c2.hex_60.Thm_GlobalTheory_CompanionTheory_IwUnit_diag_inf_up
import Theorems.hex_5d.hex_08.Thm_GlobalTheory_CompanionTheory_IwGLV_fact_low


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix Formalism.UG PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.IwGLV
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUnit
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ϖ : L} {σ : L →+* L}
namespace GlobalTheory.CompanionTheory.IwUnit
theorem _root_.solution
    (hϖ : Valued.v ϖ = ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    {x : GU σ n} (hx : x ∈ IwU σ n) :
    ∃ a ∈ IwU σ n ⊓ lowSub.subgroupOf (GU σ n), ∃ b ∈ IwU σ n ⊓ diagSub.subgroupOf (GU σ n),
      ∃ c ∈ IwU σ n ⊓ upSub.subgroupOf (GU σ n), x = a * b * c := by
  obtain ⟨a, ⟨haJ, haN⟩, b, ⟨hbJ, hbT⟩, c, ⟨hcJ, hcN⟩, e⟩ := fact_low hϖ (Subgroup.mem_subgroupOf.1 hx)
  have hx' : theta σ (a * b * c) = a * b * c := by
    rw [← e]; exact mem_GU_iff.1 x.2
  obtain ⟨ta, tb, tc⟩ := fac_descent (theta σ) (C := upSub) (B := diagSub) (A := lowSub)
    (P := btSub (id : Fin n → Fin n)) inf_le_left (fun _ hg => hg.1) low_inf_bt diag_inf_up
    (fun _ => theta_low σ) (fun _ => theta_diag σ) (fun _ => theta_up σ) haN hbT hcN hx'
  exact ⟨⟨a, mem_GU_iff.2 ta⟩, ⟨haJ, haN⟩, ⟨b, mem_GU_iff.2 tb⟩, ⟨hbJ, hbT⟩, ⟨c, mem_GU_iff.2 tc⟩,
    ⟨hcJ, hcN⟩, Subtype.ext e⟩
end GlobalTheory.CompanionTheory.IwUnit
