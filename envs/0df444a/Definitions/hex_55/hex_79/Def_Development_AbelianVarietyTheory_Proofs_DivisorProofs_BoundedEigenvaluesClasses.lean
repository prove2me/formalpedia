-- Prove2me | Definitions.hex_55.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedEigenvaluesClasses
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T18:45:23.022071+00:00
-- url     : https://prove2.me/theorems/55794049-db32-5332-8ac9-70158d597148
-- title:
--   Bounded Eigenvalues Classes
-- statement:
--   Definitions and structural lemmas for Bounded Eigenvalues Classes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedEigenvaluesClasses.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_ae.hex_a2.Def_GroundTheory_Brauer_TensorSimple
import Definitions.hex_64.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootCharpolyOfIsRootMinpoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount Polynomial
open scoped TensorProduct Classical
namespace GlobalTheory.GlobEig
end GlobalTheory.GlobEig
namespace GlobalTheory.GlobEig
variable {p : ℕ} [Fact p.Prime]
noncomputable def rhoE (G : HTGroup p) (i : Fin G.m) : G.C →+* Matrix (Fin G.n) (Fin G.n) (PadicAlgCl p) :=
  (RingHom.mapMatrix (algebraMap (G.Fw i) (PadicAlgCl p))).comp (G.rho i)
end GlobalTheory.GlobEig
namespace GlobalTheory.GlobEig
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.GlobEig
namespace GlobalTheory.GlobEig
end GlobalTheory.GlobEig


