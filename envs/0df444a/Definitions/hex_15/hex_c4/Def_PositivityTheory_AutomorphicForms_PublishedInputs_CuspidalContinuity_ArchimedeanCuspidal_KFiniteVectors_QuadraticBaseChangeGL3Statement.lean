-- Prove2me | Definitions.hex_15.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_QuadraticBaseChangeGL3Statement
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_QuadraticBaseChangeGL3Statement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:35.001131+00:00
-- url     : https://prove2.me/theorems/15c4007b-d93f-5dba-b888-5c3ed2d2c0b5
-- title:
--   Quadratic Base Change GL3 Statement
-- statement:
--   Definitions and structural lemmas for Quadratic Base Change GL3 Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/QuadraticBaseChangeGL3Statement.lean

import Definitions.hex_8c.hex_08.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_ComplexMatrix3
import Definitions.hex_20.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_SSmoothW
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_c2.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_EulerProducts_GenStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace Ad3.K
def Explicit (D : Dat) (L : GP.Loc D) : Prop :=
  (∀ v : Pl, L.VF v = LFS.VF (GP.psiF v) (V2 (GP.psiF v) (D.ν v) (D.ν v)⁻¹)) ∧
    L.VR = Submodule.span ℂ (Set.range (LR.sec D.k))
variable (K : Type) [Field K] [NumberField K]
def QuadraticBaseChangeGL3Statement : Prop :=
  Module.finrank ℚ K = 2 → IsTotallyComplex K → ∀ (D : Dat) (L : GP.Loc D), Explicit D L → ∀ hV : WhA (GP.VA L),
    QOut D (GP.VA L) hV → ∃ DK : DatK K, DK.k = D.k ∧ BCOf D DK ∧ AnK DK
end Ad3.K


