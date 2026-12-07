-- Prove2me | Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyTwConj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyTwConj
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:02:09.647468+00:00
-- url     : https://prove2.me/theorems/fa3910f4-9781-57d4-96f4-a4f2de7dc07d
-- title:
--   Charpoly Tw Conj
-- statement:
--   Definitions and structural lemmas for Charpoly Tw Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyTwConj.lean

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_bb.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSphericalUnitStatement
import Definitions.hex_f6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedClassCountCharPolyStatement
import Definitions.hex_bc.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalUnitAlmostAllStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_25.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTwistedClassesCharpoly
import Definitions.hex_c8.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomialsStatement
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNeZeroOfTwOrbNeZero
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_7e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumRestrictedProductCountStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.BCT.FibStable
section Generic
variable {G : Type} [Group G]
def cls (θ : G →* G) (x : G) : TwCl θ := Quot.mk _ x
end Generic
section Local
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def locTerm (n : ℕ) (w : Pl E) (P : E[X]) (φ : GLw n w → ℂ) (d : TwCl (thL n w)) : ℂ :=
  if (nrmL n w d.rep).val.charpoly = atPl w P then twOrb (thL n w) (GlobalTheory.LFun.KGL w n) d.rep φ else 0
end Local
end GlobalTheory.BCT.FibStable


