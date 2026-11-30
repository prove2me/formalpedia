-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.kodaira_neron
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:33:22.849635+00:00
-- url     : https://prove2.me/submissions/a4c6ac34-ab41-46f8-847b-018159386ec7

import Mathlib
import Definitions.hex_dc.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronTate
import Definitions.hex_8e.hex_62.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronSplit
import Theorems.hex_b7.hex_c0.Thm_GroundTheory_Arith_Abelian_split_equiv
import Theorems.hex_c9.hex_77.Thm_GroundTheory_Arith_Abelian_knBound_of_not_split
import Theorems.hex_e0.hex_cc.Thm_GroundTheory_Arith_Abelian_one_le_v_iff
import Theorems.hex_bb.hex_c7.Thm_GroundTheory_Arith_Abelian_v_ne_top
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_cc.hex_69.Thm_P2M_GroundTheory_Arith_Abelian___ne_zero_of_isElliptic_2fbdf3b1f9c1
import Theorems.hex_c9.hex_bd.Thm_P2M_GroundTheory_Arith_Abelian_dvd___of_hasMultiplicativeReduction_dcac0bf59027
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing IsDiscreteValuationRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (IsLocalRing.maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
local notation "v" => addVal 𝒪
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [IsMinimal 𝒪 (W.map (algebraMap 𝒪 K))] :
    Finite ((curveK K W).Point ⧸ E0 K W) ∧
    (¬(W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪 →
      Nat.card ((curveK K W).Point ⧸ E0 K W) ≤ 4) ∧
    ((W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪 →
      IsAddCyclic ((curveK K W).Point ⧸ E0 K W) ∧
        (Nat.card ((curveK K W).Point ⧸ E0 K W) : ℕ∞) = v W.Δ) := by
  obtain ⟨π, hπ⟩ := exists_irreducible 𝒪
  by_cases hs : (W.map (algebraMap 𝒪 K)).HasSplitMultiplicativeReduction 𝒪
  · obtain ⟨e⟩ := split_equiv K W hs
    have hΔ0 : W.Δ ≠ 0 := Δ_ne_zero_of_isElliptic K W
    have hn : v W.Δ ≠ ⊤ := v_ne_top hΔ0
    have hn1 : 1 ≤ (v W.Δ).toNat := by
      have h1 := (one_le_v_iff hπ).2 (dvd_Δ_of_hasMultiplicativeReduction K W hπ
        hs.toHasMultiplicativeReduction)
      lift v W.Δ to ℕ using hn with m hm
      simp only [ENat.toNat_natCast]
      exact_mod_cast h1
    have : NeZero (v W.Δ).toNat := ⟨by omega⟩
    refine ⟨Finite.of_equiv _ e.toEquiv.symm, fun h => absurd hs h, fun _ => ⟨?_, ?_⟩⟩
    · exact isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective
    · rw [Nat.card_congr e.toEquiv, Nat.card_zmod, ENat.natCast_toNat hn]
  · have hb := knBound_of_not_split K W hπ hs
    exact ⟨hb.1, fun _ => hb.2, fun h => absurd h hs⟩
end GroundTheory.Arith.Abelian
