-- Prove2me | solution 2 for GlobalTheory.UnrOff.intAE_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T12:17:52.422414+00:00
-- url     : https://prove2.me/submissions/a16b2d7b-783d-41ee-9dff-173f13378a46

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterUnramifiedOffFinitePrimes
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_HostAdeleIso_intAE_mul_mem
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
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.UnrOff
theorem _root_.solution {D : D7} {x y : Af D.host.F ⊗[D.host.F] D.host.E} (hx : x ∈ intAE D) (hy : y ∈ intAE D) :
    x * y ∈ intAE D := by
  first
  | exact (GlobalTheory.HostAdeleIso.intAE_mul_mem D hx hy)
  | (intros; exact (GlobalTheory.HostAdeleIso.intAE_mul_mem D hx hy))
  | (apply GlobalTheory.HostAdeleIso.intAE_mul_mem <;> first | assumption | infer_instance)
