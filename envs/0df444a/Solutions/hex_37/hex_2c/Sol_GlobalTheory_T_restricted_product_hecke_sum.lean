-- Prove2me | solution 1 for GlobalTheory.T.restricted_product_hecke_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T06:40:43.378397+00:00
-- url     : https://prove2.me/submissions/7cd0145e-08fa-435f-9019-26caa348a84e

import Mathlib
import Definitions.hex_44.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSum
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_87.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPairProjection
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_1b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisExtra
import Definitions.hex_97.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSumFiberDecompositionStatement
import Definitions.hex_29.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteRestrictedProductQuotientStatement
import Definitions.hex_db.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictedProductHeckeSumStatement
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_11.hex_7f.Thm_GlobalTheory_CompanionTheory_FinActSum_sum_formula
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.FA
open scoped Classical
open GlobalTheory.CompanionTheory.FinActS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι Γ : Type} [Group Γ] {Hl : ι → Type} [∀ i, Group (Hl i)] (p : ∀ i, Γ →* Hl i) (e : ∀ i, Hl i →* Γ) (KH V : ∀ i, Subgroup (Hl i)) (f : ∀ i, Hl i → ℂ)
    (hpe : ∀ i m, p i (e i m) = m) (hpe' : ∀ i j m, i ≠ j → p j (e i m) = 1)
    (hsep : ∀ x y : Γ, (∀ i, p i x = p i y) → x = y)
    (hev : ∀ x, ∀ᶠ i in cofinite, p i x ∈ KH i)
    (hVK : ∀ i, V i ≤ KH i) (hVi : ∀ i, (V i).relIndex (KH i) ≠ 0)
    (hVe : ∀ᶠ i in cofinite, V i = KH i)
    (hfV : ∀ i, ∀ u ∈ V i, ∀ x, f i (x * u) = f i x)
    (hfs : ∀ i, {q : Hl i ⧸ V i | f i q.out ≠ 0}.Finite)
    (T : List ι) (hT : T.Nodup) (g : Γ → ℂ) (hg : ∀ u, (∀ i, p i u ∈ V i) → ∀ x, g (x * u) = g x) (y : Γ),
    ∑ᶠ q : Γ ⧸ (⨅ i, (V i).comap (p i)),
        (∏ᶠ j, if j ∈ T then f j (p j q.out) else (V j : Set (Hl j)).indicator (1 : Hl j → ℂ) (p j q.out)) * g (y * q.out) =
      (T.map fun i => (((V i).relIndex (KH i) : ℕ) : ℂ)).prod *
        T.foldr (fun i g' x => hint (KH i) fun m => f i m * g' (x * e i m)) g y := by
  first | exact @GlobalTheory.CompanionTheory.FinActSum.sum_formula | exact GlobalTheory.CompanionTheory.FinActSum.sum_formula | (intros; apply GlobalTheory.CompanionTheory.FinActSum.sum_formula <;> assumption)
end _root_.GlobalTheory.T
