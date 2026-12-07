-- Prove2me | Definitions.hex_4a.hex_4b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PLocIso
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_PLocIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:33:18.277303+00:00
-- url     : https://prove2.me/theorems/4a4b5744-f65d-5075-9970-b61a13c8912f
-- title:
--   PLoc Iso
-- statement:
--   Definitions and structural lemmas for PLoc Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/ZetaCharacterDivisibility/PLocIso.lean

import Mathlib
import Definitions.hex_03.hex_59.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_ZetaCharacterDivisibility_StConj
import Definitions.hex_61.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalInvTranspose
import Definitions.hex_64.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalCompGeneralLinearGroupMapOfFieldE
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.HeckeGal GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RoadWGeo
open Formalism.MainNotions.SumRepresentations.At (sumRep)
open GlobalTheory.TripleGal (rk1)
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.Gal.TP.Sub (Cl Above unrPol)
open UpperTheory.Gal.crystallineComparison (GenericMul rootPol)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.PRep Formalism.UG GlobalTheory.DefU
open UpperTheory.Gal.Int.Div
open GlobalTheory.SplitPts in
noncomputable def cEq {E : Type} [Field E] [NumberField E] [IsCMField E] (w : HeightOneSpectrum (𝓞 E)) :
    (cpl w).adicCompletion E ≃+* w.adicCompletion E :=
  RingEquiv.ofBijective (conjLoc (conjE E) w) ⟨(conjLoc (conjE E) w).injective, fun y => ⟨psi w y, conjLoc_psi w y⟩⟩


