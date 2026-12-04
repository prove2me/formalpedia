-- Prove2me | solution 1 for GlobalTheory.LFun.SatCompare.isSphericalGL_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:31:50.666814+00:00
-- url     : https://prove2.me/submissions/a515b872-32de-4eda-a5cf-1f22be964b75

import Mathlib
import Definitions.hex_63.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeVecMemFixed
import Definitions.hex_10.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealWeight
import Definitions.hex_7c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedIff
import Definitions.hex_75.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalHeckeValuesSameParameters
import Definitions.hex_d3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemCharIdem
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
import Definitions.hex_ae.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSubquotientOfSameSphericalHeckeEigenvaluesStatement
import Definitions.hex_c1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CommutativeHeckeActsByScalarOnFixedVectorsStatement
import Definitions.hex_00.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPointsStatement
import Definitions.hex_9b.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentFiniteOfTriangularSignedIndicatorsStatement
import Definitions.hex_81.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitarySatakeTransformIsLaurentPolynomialStatement
import Definitions.hex_55.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryIwasawaCellBoundSmallTorusDoubleCosetStatement
import Definitions.hex_bf.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryDoubleCosetOfGLintDoubleCosetStatement
import Definitions.hex_e3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSymmetricElementaryDivisorsUnitaryStatement
import Definitions.hex_95.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMultisetSatakeEigenvalueEqStatement
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Theorems.hex_dc.hex_6b.Thm_GlobalTheory_LGrp_BorelCompletion_deltaHalf_mul_unrTorus
import Theorems.hex_c9.hex_04.Thm_GlobalTheory_LGrp_unrChar_apply
import Theorems.hex_09.hex_92.Thm_GlobalTheory_LGrp_unrChar_eq
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_LGrp_unrTorus_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_87.hex_ff.Thm_GlobalTheory_SmGL_SphCompletion_ord_completion
import Theorems.hex_9b.hex_ce.Thm_GlobalTheory_SmGL_unrChar_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun GlobalTheory.LFun.SatCompare
open Formalism.UG GlobalTheory.PRep GlobalTheory.LFun GlobalTheory.LGrp NumberField IsDedekindDomain
open GlobalTheory.WeylGL
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {n : ℕ}
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GL (Fin n) (w.adicCompletion E)) V} {ρ : Representation ℂ (GL (Fin n) (w.adicCompletion E)) W}
  {B : Multiset ℂˣ}
namespace GlobalTheory.LFun.SatCompare
theorem _root_.solution (α : Fin n → ℂˣ) (φ : GL (Fin n) (w.adicCompletion E) → ℂ) :
    letI := GlobalTheory.LocalData.complRel w
    haveI := GlobalTheory.LocalData.isLocalField w
    Formalism.UG.IsSpherical E w (fun i => (α i : ℂ)) φ ↔
      ∀ (b : (borelGL (w.adicCompletion E) (Fin n)).Q) g, ∀ k ∈ KGL w n, φ (b * g * k) =
        ((borelGL (w.adicCompletion E) (Fin n)).deltaHalf b : ℂ) *
          unrTorus (vZ (w.adicCompletion E)) α ((borelGL (w.adicCompletion E) (Fin n)).p b) * φ g := by
  letI := GlobalTheory.LocalData.complRel w
  haveI := GlobalTheory.LocalData.isLocalField w
  have e0 : unrTorus (vZ (w.adicCompletion E)) α = unrTorus
      (Valued.v : Valuation (w.adicCompletion E) (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom α := by
    refine MonoidHom.ext fun t => ?_
    rw [unrTorus_apply, unrTorus_apply]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [unrChar_eq, GlobalTheory.SmGL.unrChar_apply, GlobalTheory.SmGL.SphCompletion.ord_completion]
    rfl
  have e := GlobalTheory.LGrp.BorelCompletion.deltaHalf_mul_unrTorus E w n α
  rw [e0]
  constructor
  · intro h b g k hk
    rw [h b g k (fun _ _ hij => b.2 hij) hk, ← e b]
  · intro h b g k hb hk
    rw [h ⟨b, fun _ _ hij => hb _ _ hij⟩ g k hk, ← e ⟨b, fun _ _ hij => hb _ _ hij⟩]
end GlobalTheory.LFun.SatCompare
