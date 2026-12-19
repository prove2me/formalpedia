-- Prove2me | Definitions.hex_d5.hex_f4.Def_CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
-- name    : CVQKD_VirtualSymmetry_MeasuredRecovery_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:59.937483+00:00
-- url     : https://prove2.me/theorems/d5f470e2-b4d5-5c52-bda4-d55da0053309
-- title:
--   CVQKD Gaussian definitions for VirtualSymmetry / MeasuredRecovery (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.VirtualSymmetry.MeasuredRecovery` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_VirtualSymmetry_MeasuredRecovery` with the additional declarations required specifically by the Gaussian-modulation proof. The actual ordinary optical measurement intertwines the fixed copy compression and the constructed physical recovery channel. The untruncated physical-to-Eve equivalence is used throughout; only the canonical state is proved to lie in the finite copy image. Specifically, it provides `physicalRecoveryCLM`, `physicalRecoveryCLM_classical`, `physicalRecoveryCLM_positive`, `physicalRecoveryCLM_toTC`, `physicalRecoveryCLM_trace` (5 declarations in total).
--
--   Mathematically, these definitions belong to the virtual Gaussian symmetrization and canonical physical-transport comparisons layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.VirtualSymmetry.MeasuredRecovery` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/VirtualSymmetry/MeasuredRecovery.lean#L53-L92

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e6.hex_b8.Def_CVQKD_Purification_CanonicalVector
import Definitions.hex_fb.hex_93.Def_CVQKD_Purification_EveCutoff
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_c8.hex_ce.Def_CVQKD_Purification_FiniteEnsemble
import Definitions.hex_52.hex_6f.Def_CVQKD_Purification_FullCopyTensor
import Definitions.hex_73.hex_fd.Def_CVQKD_Purification_OccupationCutoff
import Definitions.hex_8a.hex_51.Def_CVQKD_Purification_PhysicalFlag
import Definitions.hex_00.hex_f9.Def_CVQKD_Purification_PhysicalRecovery
import Definitions.hex_eb.hex_5c.Def_CVQKD_Purification_PhysicalRecoveryDefinitions
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_ec.hex_3e.Def_CVQKD_TraceClass_Finite
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4c.hex_3b.Def_CVQKD_TraceClass_MatrixInterface
import Definitions.hex_f8.hex_06.Def_CVQKD_TraceClass_OutputAction
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Definitions.hex_7e.hex_7a.Def_CVQKD_VirtualSymmetry_Compression
import Definitions.hex_2d.hex_c3.Def_CVQKD_VirtualSymmetry_MeasuredFiniteBra
import Definitions.hex_ec.hex_85.Def_CVQKD_VirtualSymmetry_MeasuredRecovery

/-! The actual ordinary optical measurement intertwines the fixed copy
compression and the constructed physical recovery channel. The untruncated
physical-to-Eve equivalence is used throughout; only the canonical state is
proved to lie in the finite copy image. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder Classical
namespace CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Purification CVQKD.Fock CVQKD.Heterodyne CVQKD.Invariant CVQKD.Operator ContinuousLinearMap
variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The constructed physical recovery as a trace-norm continuous map on all
Hermitian operators of the fixed finite canonical-copy space. -/
def physicalRecoveryCLM (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1) :
    HermitianTC (ABFinite n K) →L[ℝ] HermitianTC (Blocks (Flag n K) E) :=
  positiveMapCLM (liftPositive (physicalRecovery n K ρ e0)
    (physicalRecovery_positive n K ρ hρ hs e0 he0))
    (fun _ h => liftPositive_positive _ _ h) zero_le_one (by
      intro T _
      change (trace (physicalRecovery n K ρ e0 (toTC T))).re ≤ 1 * (trace (toTC T)).re
      rw [(physicalRecovery_spec n K ρ hρ hs e0 he0).2.1, one_mul])

@[simp] theorem physicalRecoveryCLM_toTC (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    toTC (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) = physicalRecovery n K ρ e0 (toTC T) := rfl

theorem physicalRecoveryCLM_positive (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    {T : HermitianTC (ABFinite n K)} (hT : Positive T) :
    Positive (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) :=
  physicalRecovery_positive n K ρ hρ hs e0 he0 (toTC T) hT

theorem physicalRecoveryCLM_trace (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    realTrace (physicalRecoveryCLM n K ρ hρ hs e0 he0 T) = realTrace T := by
  change (trace (physicalRecovery n K ρ e0 (toTC T))).re = (trace (toTC T)).re
  rw [(physicalRecovery_spec n K ρ hρ hs e0 he0).2.1]

theorem physicalRecoveryCLM_classical (n K : ℕ)
    (ρ : TC (EveSpace (Occupation (ABModes n)) E)) (hρ : ρ.val.IsPositive)
    (hs : sandwich (evePhotonCutoff K) ρ.val = ρ.val) (e0 : E) (he0 : ‖e0‖ = 1)
    (T : HermitianTC (ABFinite n K)) :
    FlagDiagonal (toTC (physicalRecoveryCLM n K ρ hρ hs e0 he0 T)) :=
  (physicalRecovery_spec n K ρ hρ hs e0 he0).2.2.1 (toTC T)

end CVQKD.VirtualSymmetry


