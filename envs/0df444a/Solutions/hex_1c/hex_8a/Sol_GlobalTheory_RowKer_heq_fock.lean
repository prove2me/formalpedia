-- Prove2me | solution 1 for GlobalTheory.RowKer.heq_fock
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:20.668888+00:00
-- url     : https://prove2.me/submissions/b0e00dcc-bfea-4024-9937-7f93f546dcec

import Mathlib
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
import Definitions.hex_5e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunOfMemCusp
import Definitions.hex_54.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsAutFunTransportS
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOrthogonalSumLatticeSameLatticedSpace
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_1e.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFinVecOfDual
import Definitions.hex_9d.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsFiniteDatumOfHomLatticeCosetSelfDualStatement
import Definitions.hex_91.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PureTensorOPerm
import Theorems.hex_8b.hex_db.Thm_GlobalTheory_RowKer_pureTensorO_perm
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_2e.hex_af.Thm_GlobalTheory_ChiGrid_isCartanInv_neg
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowKer
variable {D : D7}
open GlobalTheory.GridJoin
namespace GlobalTheory.RowKer
theorem _root_.solution {V1 V0 U1 U0 : HSp D} (h1 : SameSp V1 U1) (h0 : SameSp V0 U0) {ψ ψ' : AddChar (AF D.host.F) ℂ}
    {θ θ' : InfFam D} (eψ : ψ' = ψ) (eθ : θ' = θ) (hψ : IsStdChar D ψ (-1)) (hθ : IsInfFam θ)
    {s1 b1 : D.what₂.Tau → Matrix (Fin V1.rank) (Fin V1.rank) ℂ} {s0 b0 : D.what₂.Tau → Matrix (Fin V0.rank) (Fin V0.rank) ℂ}
    {t1 c1 : D.what₂.Tau → Matrix (Fin U1.rank) (Fin U1.rank) ℂ} {t0 c0 : D.what₂.Tau → Matrix (Fin U0.rank) (Fin U0.rank) ℂ}
    (ht1 : HEq t1 s1) (ht0 : HEq t0 s0) (σ1 : D.what₂.Tau → Equiv.Perm (Fin V1.rank)) (σ0 : D.what₂.Tau → Equiv.Perm (Fin V0.rank))
    (hc1 : HEq c1 fun τ => (b1 τ).submatrix id (σ1 τ)) (hc0 : HEq c0 fun τ => (b0 τ).submatrix id (σ0 τ))
    (hs1 : ∀ τ, IsCartanInv (gramAt D V1 τ) (s1 τ)) (hs0 : ∀ τ, IsCartanInv (gramAt D V0 τ) (s0 τ))
    {f : WO U1 U0 → ℂ} {f' : WO (negSp V1) V0 → ℂ} (hf : HEq f f') (hth : IsThetaFunO ψ (GlobalTheory.Grid.sgn true U1) U0 f)
    (q : PolF D V0.rank V1.rank) : ∃ p : PolF D U0.rank U1.rank,
      HEq (pureTensorO ψ θ (GlobalTheory.Grid.sgn true U1) U0 (fun τ => GlobalTheory.Grid.sgnM true (t1 τ)) t0 c1 c0 f p)
        (pureTensorO ψ' θ' (negSp V1) V0 (fun τ => -s1 τ) s0 b1 b0 f' q) := by
  obtain ⟨L, a, b, rfl⟩ := h1
  obtain ⟨L', a', b', rfl⟩ := h0
  subst eψ eθ
  cases ht1; cases ht0; cases hc1; cases hc0; cases hf
  have hth' : IsThetaFunO _ (negSp V1) V0 _ := ⟨hth.1, hth.2, hth.3, hth.4⟩
  exact ⟨_, heq_of_eq (pureTensorO_perm (S := negSp V1) (T := V0) hψ hθ (fun τ => isCartanInv_neg (hs1 τ)) hs0 b1 b0 σ1 σ0
    hth' q)⟩
end GlobalTheory.RowKer
