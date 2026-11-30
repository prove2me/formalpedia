-- Prove2me | solution 1 for GlobalTheory.CrysExt.extCrys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:34:01.887926+00:00
-- url     : https://prove2.me/submissions/d1b1b106-b08e-400d-b697-aa0e5fada859

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_98.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MkMemAdmissibleAtIffCocycle
import Definitions.hex_1b.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineExtensions
import Definitions.hex_af.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_JumpMultiplicityDual
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PeriodDataDeRhamAdmissible
import Definitions.hex_c9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteQuotientPow
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralOfNormLeOne
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenOfFgOfSpanEqTop
import Definitions.hex_9f.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrystallineIffMemH1f
import Theorems.hex_fb.hex_f0.Thm_GlobalTheory_CrysExt_extCrysAt
import Theorems.hex_ae.hex_ec.Thm_GlobalTheory_BlochKatoIntegralScalars_compactSpace_GK
import Theorems.hex_ea.hex_3a.Thm_GlobalTheory_LocalIntegers_goodO_integers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrysExt
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.N TensorProduct Module GlobalTheory.IndefiniteRowSideFullHecke.CrystallineExtensions
namespace GlobalTheory.CrysExt
theorem _root_.solution {l : ℕ} [Fact l.Prime] (P : LocPrime l)
    (hF : ∀ K : Loc.FinExt l, Formalism.MainNotions.LocalSituation.fontCore (P.PD K)) (hS : GlobalTheory.IndefiniteRowSideFullHecke.JumpMultiplicityDual.Strictness l P) :
    ExtCrys P := by
  intro K LL n emb lam hst
  haveI := GlobalTheory.BlochKatoIntegralScalars.compactSpace_GK K
  exact extCrysAt (P.PD K) ↥(Loc.OL LL) (GlobalTheory.LocalIntegers.goodO_integers l LL) (hF K)
    (hS K 1 LL hst.2.1.2.2) emb
end GlobalTheory.CrysExt
