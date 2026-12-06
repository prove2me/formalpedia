-- Prove2me | solution 1 for GlobalTheory.PointGroup.exists_lie_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:03:49.73152+00:00
-- url     : https://prove2.me/submissions/0ea3e0fd-660e-4378-aa92-da91ad808bc2

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedInOfIntegers
import Theorems.hex_58.hex_b5.Thm_GlobalTheory_PointGroup_lie_eq_zero
import Theorems.hex_16.hex_f9.Thm_GlobalTheory_PointGroup_eq_id_of_tateMap
import Theorems.hex_16.hex_68.Thm_GlobalTheory_PointGroup_exists_ker_of_lie
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_b9.hex_dd.Thm_GlobalTheory_PDivGroup_dlog_tateMap
import Theorems.hex_e4.hex_2f.Thm_GlobalTheory_PDivGroup_pairing_tateMap
import Theorems.hex_02.hex_08.Thm_GlobalTheory_ProjSpace_baseChange_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
  {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O]
  {ε : PreTilt O p} {hε : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.IsPrimitiveSystem ε}
variable [Algebra ℤ_[p] O]
namespace GlobalTheory.PointGroup
theorem _root_.solution (SW : GlobalTheory.Published.ScholzeWeinsteinB) (hv : v.Integers O)
    (H : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.HodgeTateSandwichAt hε) (G G₁ : PDivGroup p O)
    (ζ : (PDivGroup.mu p O).Tate) (hζ : Function.Injective fun a : ℤ_[p] => a • ζ)
    (B : G.Tate →ₗ[ℤ_[p]] G.dual.Tate →ₗ[ℤ_[p]] ℤ_[p]) (hB : ∀ s χ, pairing G O s χ = B s χ • ζ)
    (hB1 : Function.Surjective B) (hk : KerIsLie G B)
    (ι : G₁.Tate →ₗ[ℤ_[p]] G.Tate) (r : G.Tate →ₗ[ℤ_[p]] G₁.Tate) (hr : ∀ s, r (ι s) = s)
    (h1 : ∀ x, G₁.hodgeTateLinear x = 0 ↔ G.hodgeTateLinear (ι.baseChange O x) = 0)
    (h2 : ∀ x, G.hodgeTateLinear x = 0 → ι.baseChange O (r.baseChange O x) = x) :
    ∃ i : G₁ ⟶ G, tateMap G₁ G O i = ι ∧ Function.Bijective (lieMap G₁ G i) := by
  obtain ⟨i, hi, -⟩ := (SW p C v O hv).1 G₁ G ι fun x hx => (h1 x).1 hx
  obtain ⟨ρ, hρ, -⟩ := (SW p C v O hv).1 G G₁ r fun x hx => (h1 _).2 (by rwa [h2 x hx])
  have h3 : i ≫ ρ = 𝟙 G₁ := eq_id_of_tateMap SW hv _ fun t => by rw [tateMap_comp, hi, hρ, hr]
  refine ⟨i, hi, Function.bijective_iff_has_inverse.2 ⟨lieMap G G₁ ρ, fun y => ?_, fun y => ?_⟩⟩
  · rw [← LinearMap.comp_apply, ← lieMap_comp, h3, lieMap_id, LinearMap.id_apply]
  · rw [← LinearMap.comp_apply, ← lieMap_comp]
    obtain ⟨x, hx, hx'⟩ := exists_ker_of_lie hv hB1 hk y
    refine sub_eq_zero.1 (lie_eq_zero hv H G _ fun χ => ?_)
    have h4 : B.flip (tateMap _ _ O (dualHom G G (ρ ≫ i)) χ) = B.flip χ ∘ₗ ι ∘ₗ r :=
      LinearMap.ext fun s => hζ (by
        have := pairing_tateMap (ρ ≫ i) s χ
        rw [hB, hB, tateMap_comp, hi, hρ] at this
        exact this.symm)
    rw [LinearMap.sub_apply, lieMap_apply, ← dlog_tateMap, ← hx', ← hx', h4,
      LinearMap.baseChange_comp, LinearMap.baseChange_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, h2 x hx, sub_self]
end GlobalTheory.PointGroup
