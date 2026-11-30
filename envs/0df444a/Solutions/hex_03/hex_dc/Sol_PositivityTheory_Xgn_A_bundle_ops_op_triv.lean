-- Prove2me | solution 1 for PositivityTheory.Xgn.A_bundle_ops.op_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:38.971219+00:00
-- url     : https://prove2.me/submissions/fb770704-ea72-4949-97d3-dce5bce16a48

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_df.hex_00.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOps
import Theorems.hex_61.hex_8a.Thm_PositivityTheory_Xgn_A_bundle_ops_locFree_of_free
import Theorems.hex_97.hex_29.Thm_PositivityTheory_Xgn_A_bundle_ops_chart_le_loc
import Theorems.hex_b6.hex_43.Thm_GlobalTheory_CompanionTheory_Ar_Num_Reflexive_exists_uniform_pow
import Theorems.hex_7c.hex_fc.Thm_PositivityTheory_Xgn_t_bundle_of_family


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_bundle_ops
variable (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K]
  [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω)
namespace PositivityTheory.Xgn.A_bundle_ops
theorem _root_.solution (N : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (b : Module.Basis (Fin N) Ω V) :
    ∃ T : ChartBundle O (mseg x) N V,
      ∀ s, mseg x s ≠ 0 → ∀ v, v ∈ T.lat s ↔ ∀ i, b.repr v i ∈ chartRing O (mseg x) s := by
  let Γ : (∀ k, ι k) → AddSubgroup V := fun s =>
    ⨅ i, (chartRing O (mseg x) s).toSubring.toAddSubgroup.comap (b.coord i).toAddMonoidHom
  have hΓ : ∀ s v, v ∈ Γ s ↔ ∀ i, b.repr v i ∈ chartRing O (mseg x) s :=
    fun s v => AddSubgroup.mem_iInf
  have hL : ∀ s, LocFree (chartRing O (mseg x) s) N (Γ s) := fun s => by
    refine locFree_of_free _ _ b b.linearIndependent b.span_eq fun v => ?_
    rw [hΓ]
    constructor
    · intro hv
      exact ⟨fun i => b.repr v i, hv, (b.sum_repr v).symm⟩
    · rintro ⟨r, hr, rfl⟩ i
      rw [b.repr_sum_self]
      exact hr i
  obtain ⟨T, h⟩ := (PositivityTheory.Xgn.t_bundle_of_family O Ω K ι x N V).1 Γ
    ⟨fun s _ => (hL s).1, fun s t hs _ v hv => by
      let R := chartRing O (mseg x) t
      obtain ⟨m, hm⟩ := Reflexive.exists_uniform_pow R R.toSubring.toAddSubgroup
        (fun a ha e he => R.mul_mem ha he) _ (div_mem x s t) (fun i => b.repr v i)
        fun i => chart_le_loc x s t hs ((hΓ s v).1 hv i)
      refine ⟨m, (hΓ _ _).2 fun i => ?_⟩
      rw [map_smul]
      exact hm i⟩ fun s _ => hL s
  exact ⟨T, fun s hs v => by rw [h s hs, hΓ]⟩
end PositivityTheory.Xgn.A_bundle_ops
