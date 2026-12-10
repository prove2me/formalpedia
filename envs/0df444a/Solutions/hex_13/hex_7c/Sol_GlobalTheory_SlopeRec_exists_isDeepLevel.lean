-- Prove2me | solution 1 for GlobalTheory.SlopeRec.exists_isDeepLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T14:22:03.053451+00:00
-- url     : https://prove2.me/submissions/a39ff51d-79a2-4b4d-b551-2dd3a9704a23

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_b3.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsIsDeepOfField
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d0.hex_d5.Thm_GlobalTheory_CovTop_Inhab_rank_pos
import Theorems.hex_d4.hex_cf.Thm_GlobalTheory_Moduli_moduli_scheme_exists
import Theorems.hex_74.hex_65.Thm_GlobalTheory_SlopeRec_exists_deepField
import Theorems.hex_14.hex_49.Thm_GlobalTheory_SlopeRec_exists_deepLevel
import Theorems.hex_85.hex_e8.Thm_GlobalTheory_SlopeRec_exists_unif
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Finset Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants Formalism.HN
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt
open Formalism.L2.Pj hiding kap
open GlobalTheory.CompHt hiding rhoB
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (Q : ParamsT D L P)
variable (T : CoreJ D) (j : ℕ) {l : Level T.Q.H} (Xo : Moduli (T.Q.Dw j) l) (c : Coeff l)
  (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r) (dict : ∀ σ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r)
variable {T j}
namespace GlobalTheory.SlopeRec
theorem _root_.solution (L : SizeData₂ D) (hT : LawsJ T) (hj : InR D j) (h5 : 5 ≤ D.host.splitBound)
    (h15 : Nat.Coprime 15 (D.host.g 0 * D.host.g 1)) {n : ℕ} (hn : n ≠ 0) :
    ∃ (l : Level T.Q.H) (Xo : Moduli (T.Q.Dw j) l) (c : Coeff l) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ D.R.r)
      (dict : ∀ σ, GA D (D.sp.W j) → Σ k, Frame ((U σ).X k).Ψ D.R.r),
      IsDeepLevel L T j Xo c U dict ∧ IsTypeLevel l ∧ ∃ ζ : c.F, IsPrimitiveRoot ζ n := by
  have hpos := GlobalTheory.CovTop.Inhab.rank_pos T.toCore hT.pins j hj
  obtain ⟨l, hl, ht⟩ := exists_deepLevel L hT.pins h5 h15
  obtain ⟨Xo⟩ := GlobalTheory.Moduli.moduli_scheme_exists _ _ (T.Q.Dw j) l hpos
  obtain ⟨c, le, h1, h2, h3, h4⟩ := exists_deepField T hpos Xo hn
  obtain ⟨U, dict, h6, h7⟩ := exists_unif hT hj hl.2.1 Xo c
  exact ⟨l, Xo, c, U, dict, ⟨hl, le, h1, h2, h3, h6, h7⟩, ht, h4⟩
end GlobalTheory.SlopeRec
