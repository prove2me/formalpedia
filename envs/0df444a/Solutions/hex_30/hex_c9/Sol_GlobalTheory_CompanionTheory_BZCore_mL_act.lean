-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZCore.mL_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:02:09.734348+00:00
-- url     : https://prove2.me/submissions/ea4daed0-7b3d-4305-9af5-bdc0ccdb0d2b

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_b8.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClopenCoset
import Theorems.hex_c6.hex_91.Thm_GlobalTheory_CompanionTheory_BZCore_actF_ind
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZCore
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {d : ℕ} {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CompanionTheory.BZCore
theorem _root_.solution (X : Representation ℂ (GL (Fin d) k) V) (Y : Representation ℂ (GL (Fin d) k) V')
    (B : SchF k d V →ₗ[ℂ] SchF k d V' →ₗ[ℂ] ℂ)
    (hG : ∀ g f f', B (actF X g f) (actF Y g f') = B f f') (g : GL (Fin d) k) (L : COSub k d) (x : Fin d → k)
    (a : V) (a' : V') :
    mL B (L.act g) ((g : Matrix (Fin d) (Fin d) k).mulVec x) (X g a) (Y g a') = mL B L x a a' := by
  rw [mL, mL, ← hG g (ind L x a) (ind L 0 a'), actF_ind, actF_ind, mulVec_zero]
end GlobalTheory.CompanionTheory.BZCore
