-- Prove2me | solution 1 for P2M_GlobalTheory_SenCompare__D_mem_Ni_68d1a2f2b8a6
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:36:07.454558+00:00
-- url     : https://prove2.me/submissions/d2aa82b1-9d2f-4e04-bb17-522281d6a654

import Definitions.hex_ba.hex_1e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DiagonalQuotientEigen
import Definitions.hex_a1.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_SenWeights
import Definitions.hex_60.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsInvMultOfIsGenWith
import Definitions.hex_6d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachDeltaInvariantCoboundaries
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc TensorProduct GlobalTheory.IndefiniteRowSideFullHecke
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
theorem _root_.solution {i : ZMod n} (g : W.Gam) {x : W.DD T} (hx : x ∈ SenWeightsAlt.Ni W T i) :
    W.γD T g x ∈ SenWeightsAlt.Ni W T i  := by
  have hsm : ∀ (g : W.Gam) (a : LetA O n) (y : W.DD T), W.γD T g (a • y) = letγ (n := n) (W.γ₀ g) a • W.γD T g y := by
    intro g a y
    rw [← algebraMap_smul W.EE a y, W.γD_smul, W.γE_ext, algebraMap_smul]
  have hl : ∀ (g : W.Gam) (i : ZMod n), letγ (n := n) (W.γ₀ g) (letE (O := O) i) = letE i := by
    intro g i
    funext j
    simp [letγ, letE, Pi.single_apply]
  have hΔ : ∀ (g : W.Gam) (x : W.DD T), x ∈ W.NΔ T → W.γD T g x ∈ W.NΔ T := by
    intro g x hx
    refine ⟨W.N_Γ T g x hx.1, fun δ hδ => ?_⟩
    rw [← W.γD_mul, mul_comm, W.γD_mul, hx.2 δ hδ]
  have hNl : ∀ (g : W.Gam) (i : ZMod n) (x : W.DD T), x ∈ W.Nl T i → W.γD T g x ∈ W.Nl T i := by
    intro g i x hx
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨W.γD T g y, W.N_Γ T g y hy, ?_⟩
    show (letE (O := O) i : LetA O n) • (W.γD T g y) = W.γD T g ((letE (O := O) i : LetA O n) • y)
    rw [hsm, hl]
  obtain ⟨hxΔ, hxl⟩ := Submodule.mem_inf.mp hx
  exact Submodule.mem_inf.mpr ⟨hΔ g x hxΔ, hNl g i x hxl⟩



