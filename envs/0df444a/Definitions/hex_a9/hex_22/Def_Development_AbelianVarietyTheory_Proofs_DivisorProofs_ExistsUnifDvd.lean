-- Prove2me | Definitions.hex_a9.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifDvd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnifDvd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:34:19.831409+00:00
-- url     : https://prove2.me/theorems/a9223a1c-28ed-5d9c-a467-57250ea21566
-- title:
--   Exists Unif Dvd
-- statement:
--   Definitions and structural lemmas for Exists Unif Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnifDvd.lean

import Mathlib
import Definitions.hex_47.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LiftFrameEmbeddingBase
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_bf.hex_63.Thm_Formalism_L2_G_setting
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_ca.hex_f5.Thm_PI_TermsAtPtFiniteW_HeisW_alg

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
open Formalism.CohomologicalDescent.DepthNonnegative Formalism.CohomologicalDescent.ShortWeightBounds GlobalTheory.ExpFrame
namespace GlobalTheory.ExpModel
open GlobalTheory.ExpTie
end GlobalTheory.ExpModel
namespace GlobalTheory.ExpModel
open GlobalTheory.ExpTie
section Sub
variable {ι : Type} {N : ℕ} {lam : ι → ℕ → ℕ} (X : HidaSetting ι N lam) (ϖ : X.O)
abbrev Red : Type := NablaT X.O N lam ⧸ scaleSub X.A (NablaT X.O N lam) ϖ
abbrev SimpIx : Type :=
  Σ E : Submodule X.A (Red X ϖ), {N' : Submodule X.A E // IsSimpleModule X.A (E ⧸ N')}
abbrev SimpMod (μ : SimpIx X ϖ) : Type := μ.1 ⧸ μ.2.1
variable {X ϖ}
end Sub
end GlobalTheory.ExpModel
namespace GlobalTheory.ExpModel
section SubF
variable {l : ℕ} [Fact l.Prime] {ι : Type} [DecidableEq ι] {N : ℕ} (F : Frame l ι N) (lam : ι → ℕ → ℕ)
  (jK : F.K →* alg F.O N lam) [Module F.T (Forms F.O (A := alg F.O N lam) F.Γ jK (NablaT F.O N lam))]
  [IsScalarTower F.O F.T (Forms F.O (A := alg F.O N lam) F.Γ jK (NablaT F.O N lam))] (m : Ideal F.T) [m.IsPrime] (ϖ : F.O)
abbrev modA (μ : SimpIx (F.setting lam jK m) ϖ) : Module (alg F.O N lam) (SimpMod (F.setting lam jK m) ϖ μ) :=
  (inferInstance : Module (F.setting lam jK m).A (SimpMod (F.setting lam jK m) ϖ μ))
end SubF
end GlobalTheory.ExpModel
end


