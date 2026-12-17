-- Prove2me | Definitions.hex_87.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClass
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClass
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:58:23.572473+00:00
-- url     : https://prove2.me/theorems/872daa04-9cc6-5d94-94e5-8485eb7198f3
-- title:
--   Level Character Twisted Class
-- statement:
--   Definitions and structural lemmas for Level Character Twisted Class, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_1f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevIsReadsTw
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterEqOneOfDeepAtSplitBadPlace
import Definitions.hex_e9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTrivialNearOneOfLocalBadPlaces
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyNhdsOneAdelicMatrixCongruentOneAtPrime
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_0a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBadPrimeOverBadPlaceOfChain
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_af.hex_07.Thm_GlobalTheory_ShFam_LocTie_lat
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TopVal.LevTw
section Gen
open NumberField IsDedekindDomain Formalism.BasicNotions _root_.Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
end Gen
section Cols
open NumberField IsDedekindDomain Formalism.BasicNotions _root_.Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT Matrix GlobalTheory.EX
open Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)
def LevRead (l : I.Laws) (Z : TC.Later B (I.cols l)) {T : Type} (L : LevCh (I.rec7 l Z) T) (P : LevelP L.Pg (I.rec7 l Z).R.r ℂ)
    (tup : T → I.ι) : Prop :=
  ∀ t, tup t ≠ I.mu0 → ∀ (bad : Set (HeightOneSpectrum (𝓞 (I.rec7 l Z).host.F)))
    (S : StepLevel (I.rec7 l Z).host.F (I.rec7 l Z).host.E (sigD (I.rec7 l Z)) (gramP (I.rec7 l Z)) 1 (I.rec7 l Z).R.f bad) y lat st,
    (∀ v ∈ bad, v ∈ badG (I.rec7 l Z) ∨ I.UnderQ (tup t) v) → (∃ n : ℕ, 0 < n ∧ ∀ κ, S.chi κ ^ n = 1) →
    I.ReadsP (tup t) S.Lb S.U S.chi y lat st →
    LevIs S (levS _ L.βX (Lev.datY _ (I.rec7 l Z).R.r (I.rec7 l Z).R.t (I.rec7 l Z).R.m r_le_X L.Pg (L.Q t) P L.chi (L.xiR t) Lev.Frm.B))
      (Lev.levChi _ L.βX (Lev.datY _ (I.rec7 l Z).R.r (I.rec7 l Z).R.t (I.rec7 l Z).R.m r_le_X L.Pg (L.Q t) P L.chi (L.xiR t) Lev.Frm.B))
end Cols
section Pack
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem.Col2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end Pack
end GlobalTheory.TopVal.LevTw
end


