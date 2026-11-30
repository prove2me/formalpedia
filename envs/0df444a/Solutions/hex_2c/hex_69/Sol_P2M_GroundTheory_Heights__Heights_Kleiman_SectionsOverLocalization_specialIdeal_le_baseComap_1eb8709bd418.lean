-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_specialIdeal_le_baseComap_1eb8709bd418
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:30:45.35183+00:00
-- url     : https://prove2.me/submissions/8b859b58-a7e8-4f17-928d-c60f3226dbe0

import Mathlib
import Definitions.hex_ac.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsModelWithBaseExOPnPt
import Definitions.hex_00.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailLast
import Definitions.hex_40.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastAlt
import Definitions.hex_bc.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsMultiProjPrimeBaseComap
import Definitions.hex_69.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSpecialCurves
import Theorems.hex_6b.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_rename_mem_mIdealOver_71ac475c55b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim)
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type}
    [DecidableEq K] {ι : K → Type} {Ω : Type}
    [Field Ω] [Algebra O Ω] (y : (Σ k, ι k) → Ω) (k₀ : K) {N : ℕ} (e : ι k₀ ≃ Fin (N + 1))
    {x : Fin (N + 1) → Ω} (hx : x = IndefiniteRowSideFullHecke.Kleiman2.blockVec y k₀ ∘ e.symm)
    {W : Ideal (NumbersDVR.MRing ι (IsLocalRing.ResidueField O))}
    (hW : NumbersDVR.specialIdeal (mIdealOver O y) ≤ W) :
    NumbersDVR.specialIdeal (mIdealOver O (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x)) ≤
      baseComap (IsLocalRing.ResidueField O) k₀ e W := by
  rw [NumbersDVR.specialIdeal, Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap, baseComap, Ideal.mem_comap, ← map_rename]
  exact hW (Ideal.mem_map_of_mem _ (rename_mem_mIdealOver O y k₀ e hx hf))
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
