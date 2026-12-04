-- Prove2me | solution 1 for GlobalTheory.NL.FrobeniusMatrixUniqueness.phi_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:04:21.62951+00:00
-- url     : https://prove2.me/submissions/a6381cc8-60b5-47d4-9b8b-c2bcd99d5998

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_7f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NBasisLoc
import Definitions.hex_33.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionXQFrobenius
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapConstantCoeffEqOne
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachFreeLatticeEqWachLatticeInvertXStatement
import Definitions.hex_b5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachModuleUniquenessCharacterisation
import Theorems.hex_e3.hex_1e.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_exists_pow_uniform
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_NL_FrobeniusMatrixUniqueness_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.FrobeniusMatrixUniqueness
open Formalism.MainNotions.DeltaInvariantLattices
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace GlobalTheory.NL.FrobeniusMatrixUniqueness
theorem _root_.solution {r : ℕ} {S : Submodule (LetA O n) (W.DD T)} (bS : Module.Basis (Fin r) (LetA O n) ↥S)
    (h : ∀ x ∈ S, ∃ k : ℕ, W.Q ^ k • W.φD T x ∈ S) :
    ∃ (e : ℕ) (F : Matrix (Fin r) (Fin r) (LetA O n)),
      ∀ k, W.Q ^ e • W.φD T (bS k) = ∑ i, F i k • (bS i : W.DD T) := by
  obtain ⟨e, he⟩ := exists_pow_uniform W.Q (fun k => W.φD T (bS k)) (fun k => h _ (bS k).2)
  choose c hc using fun k => coords bS (he k)
  exact ⟨e, Matrix.of fun i k => c k i, hc⟩
end GlobalTheory.NL.FrobeniusMatrixUniqueness
