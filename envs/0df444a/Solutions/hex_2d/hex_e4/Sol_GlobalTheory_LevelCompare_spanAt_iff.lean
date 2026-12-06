-- Prove2me | solution 1 for GlobalTheory.LevelCompare.spanAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:28:04.616122+00:00
-- url     : https://prove2.me/submissions/14bcc2a2-6b98-4b4a-b37e-0d0b5caa6904

import Mathlib
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GradedSeries
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfSumSmul
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqOfApply
import Definitions.hex_79.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntitoneFiltrationExistsAdaptedLinearIndepSet
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLevelExpansionAtRootOfUnity
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Theorems.hex_c2.hex_19.Thm_P2M_GlobalTheory_LevelCompare_finite__Di_d79822f0d1e0
import Theorems.hex_cc.hex_e1.Thm_GlobalTheory_LevelCompare_pull_iff
import Theorems.hex_a5.hex_3d.Thm_GlobalTheory_LevelCompare_fil_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_56.Thm_GlobalTheory_NL_CompD_mu_one
import Theorems.hex_24.hex_8f.Thm_GlobalTheory_NL_CompD_others_le_compKer
import Theorems.hex_c7.hex_4a.Thm_GlobalTheory_NL_LevPt_lev_values
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_NL_WDiv_lev_dense


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelCompare
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.DeltaInvariantLattices TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachTie GlobalTheory.SenLines
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n) (T : LocLat G Qp LL O) (i : ZMod n) (ζ : LL)
namespace GlobalTheory.LevelCompare
theorem _root_.solution [CharZero LL] [IsDomain O] [IsFractionRing O LL] (hT : IsCrys PD T.ρ) (τ : K →ₐ[Qp] LL)
    (hζ : IsPrimitiveRoot ζ (PD.p ^ W.s)) (hO : ∃ μ : O, algebraMap O LL μ = ζ)
    (ι : LL →ₐ[Qp] BdR) (hι : ∀ c, ι (τ c) = algebraMap K BdR c)
    (c1 : ∀ (r : ℕ) (d : Fin r → T.V ⊗[Qp] B) (b : Fin r → BdR), (∀ a, d a ∈ DcrisL PD T.ρ (W.emb i)) →
      LinearIndependent LL d →
      ∑ a, mulVR T (b a) (ιV PD (LL := LL) (V := T.V) (d a)) ∈ compKer T ι → ∀ a, b a = 0)
    (c3 : ∀ w ∈ DdRE PD T.ρ τ, ∃ d ∈ DcrisL PD T.ρ (W.emb i),
      ιV PD (LL := LL) (V := T.V) d - w ∈ GlobalTheory.NL.CompD.others PD T τ) :
    SpanAt W T i ζ τ ↔ CoeffAt W T i ζ τ := by
  haveI := finite_ιDi W T i hT
  obtain ⟨w, hw, hQ⟩ := ((GlobalTheory.NL.LevPt.lev_values W i ζ ⟨_, hζ⟩).2.2.1 hζ).1
  refine and_congr (pull_iff W T i ζ hw hQ) (fil_iff W T i ζ τ ?_ ?_ fun w hw => ?_)
  · obtain ⟨μ, rfl⟩ := hO
    exact GlobalTheory.NL.WDiv.lev_dense W i μ hζ
  · rintro _ ⟨d, hd, rfl⟩ ho
    by_cases h0 : d = 0
    · rw [h0, map_zero]
    have h1 := c1 1 (fun _ => d) (fun _ => 1) (fun _ => hd) (linearIndependent_unique_iff.2 h0) (by
      rw [Fin.sum_univ_one, show mulVR T (1 : BdR) (ιV PD (LL := LL) (V := T.V) d) = _ from
        GlobalTheory.NL.CompD.mu_one (LL := LL) _]
      exact GlobalTheory.NL.CompD.others_le_compKer PD T τ ι hι ho) 0
    exact absurd (by rw [← mul_one (PD.ι _), h1, mul_zero]; exact zero_mem _) PD.not_mem_filtration_two
  · obtain ⟨d, hd, e⟩ := c3 w hw
    exact ⟨_, ⟨d, hd, rfl⟩, e⟩
end GlobalTheory.LevelCompare
