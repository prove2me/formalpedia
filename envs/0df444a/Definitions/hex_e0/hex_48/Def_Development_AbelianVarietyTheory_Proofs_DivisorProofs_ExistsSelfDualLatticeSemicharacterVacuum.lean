-- Prove2me | Definitions.hex_e0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeSemicharacterVacuum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfDualLatticeSemicharacterVacuum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:33:53.655023+00:00
-- url     : https://prove2.me/theorems/e0487e59-d9dc-5c3d-a11d-cefdb4d10c89
-- title:
--   Exists Self Dual Lattice Semicharacter Vacuum
-- statement:
--   Definitions and structural lemmas for Exists Self Dual Lattice Semicharacter Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSelfDualLatticeSemicharacterVacuum.lean

import Mathlib
import Definitions.hex_7f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHermitianFormScaledCoordinateEq
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_bd.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsSemicharacterCompletedSelfDualLattice
import Definitions.hex_76.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalPointFinitePartIsotropicPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
namespace GlobalTheory.SemiCharValue
end GlobalTheory.SemiCharValue


