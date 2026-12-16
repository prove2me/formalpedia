-- Prove2me | solution 3 for GlobalTheory.CMRiem.rat_of_span
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:20:22.519599+00:00
-- url     : https://prove2.me/submissions/f2e692bc-edde-4675-8d23-04fd7f86d069

import Mathlib
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_b0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmPointHodgePeriodFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMRiem
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I]
theorem solution {L : Set E} (hL : Submodule.span ℚ L = ⊤) (f : E →+ ℝ)
    (hf : ∀ x ∈ L, ∃ q : ℚ, f x = q) (x : E) : ∃ q : ℚ, f x = q := by
  have key : ∀ x ∈ Submodule.span ℚ L, ∃ q : ℚ, f x = q := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact hf x hx
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb]; push_cast; ring⟩
    | smul c x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨c * a, by rw [map_rat_smul f c x, ha, Rat.smul_def]; push_cast; ring⟩
  exact key x (hL ▸ Submodule.mem_top)
