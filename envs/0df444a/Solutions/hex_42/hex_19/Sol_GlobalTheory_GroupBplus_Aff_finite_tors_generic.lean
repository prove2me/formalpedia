-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Aff.finite_tors_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:30:55.728616+00:00
-- url     : https://prove2.me/submissions/e88b431a-301e-4a79-ad4f-dfdf93072612

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPrechartPointsSeparateStatement
import Definitions.hex_b5.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTorsionPrechartCoverStatement
import Definitions.hex_bb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderHopfComultiplicationStatement
import Definitions.hex_f0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderFiniteProjectiveStatement
import Definitions.hex_cd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderComultiplicationStatement
import Definitions.hex_0c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOrderHopfIsoStatement
import Definitions.hex_26.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointOfHopfOrderStatement
import Definitions.hex_24.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelStructureHopf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ac.hex_70.Thm_GlobalTheory_HeckeTate_IsUnimod_bij
import Theorems.hex_df.hex_26.Thm_GlobalTheory_T_exists_finite_torsion_prechart_cover
import Theorems.hex_8f.hex_d1.Thm_GlobalTheory_T_torsion_prechart_points_separate
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
namespace GlobalTheory.GroupBplus.Aff
theorem _root_.solution (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [IsAlgClosed K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
    (hG : IsSemiAbelian G) (N : ℕ) (hN : N ≠ 0) : Finite (Tors G N K) := by
  obtain ⟨Idx, hI, q, c, hc⟩ := GlobalTheory.T.exists_finite_torsion_prechart_cover R K G hG N hN
  have hfin : ∀ i, Finite ((c i).C →ₐ[R] K) := fun i => (GlobalTheory.T.torsion_prechart_points_separate R K G hG N hN (q i) (c i)).1
  refine Finite.of_surjective (fun x : Σ i, ((c i).C →ₐ[R] K) => torsMap x.2 (c x.1).j) fun z => ?_
  obtain ⟨i, hi⟩ := hc K z
  obtain ⟨ψ, -, hψ⟩ := ((c i).bij K).surjOn hi
  exact ⟨⟨i, ψ⟩, hψ⟩
end GlobalTheory.GroupBplus.Aff
