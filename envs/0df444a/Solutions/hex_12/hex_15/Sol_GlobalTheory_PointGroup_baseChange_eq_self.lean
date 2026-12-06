-- Prove2me | solution 1 for GlobalTheory.PointGroup.baseChange_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:08:34.064454+00:00
-- url     : https://prove2.me/submissions/b9af66d3-9a45-4ca4-873c-0907f7fd3147

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_07.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPdivGroupForPointStatement
import Definitions.hex_99.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTatePairingSandwichStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Definitions.hex_c4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSandwichLatticeRep
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_02.hex_08.Thm_GlobalTheory_ProjSpace_baseChange_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.PointGroup
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C]
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C] [Algebra ℤ_[p] O]
  [Algebra ℤ_[p] C] [IsScalarTower ℤ_[p] O C] {Λ : Type} [CommRing Λ] [StarRing Λ]
  (P : Point p v O Λ)
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O]
omit [IsAlgClosed C] [CharZero C]
namespace GlobalTheory.PointGroup
theorem _root_.solution {T : Type} [AddCommGroup T] [Module ℤ_[p] T] (S : Submodule ℤ_[p] T)
    (g : T →ₗ[ℤ_[p]] T) (hg : ∀ s : S, g s = s) (w : C ⊗[ℤ_[p]] T) (hw : w ∈ S.baseChange C) :
    g.baseChange C w = w := by
  obtain ⟨w, rfl⟩ := hw
  have h : g ∘ₗ S.subtype = S.subtype := LinearMap.ext hg
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, h]
end GlobalTheory.PointGroup
