-- Prove2me | solution 1 for GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.Cj.blockDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:44:05.365674+00:00
-- url     : https://prove2.me/submissions/2b080271-8348-4502-a1d0-25d84dfe6826

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
import Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
import Theorems.hex_5c.hex_33.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_one
import Theorems.hex_4d.hex_ad.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_sub
import Theorems.hex_42.hex_e3.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_smul
import Theorems.hex_69.hex_c5.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_add
import Theorems.hex_ee.hex_f6.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_Cj_toPoly
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
variable {A K : Type} [CommRing A] [CommRing K] {n : ℕ}
variable {f : A →+* K} {P : GL (Fin n) K} {a a' b b' : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
namespace Cj
theorem _root_.solution (hf : Function.Injective f) (h : Cj f P a a') (h' : Cj f P b b') :
    Matrix.det ((Polynomial.X : Polynomial A) • a'.map (Polynomial.C (R := A)) -
      b'.map (Polynomial.C (R := A)) + 1 - a'.map (Polynomial.C (R := A))) =
    Matrix.det ((Polynomial.X : Polynomial A) • a.map (Polynomial.C (R := A)) -
      b.map (Polynomial.C (R := A)) + 1 - a.map (Polynomial.C (R := A))) :=
  Cj.det (f := Polynomial.mapRingHom f) (Polynomial.map_injective f hf)
    ((((h.toPoly.smul _).sub h'.toPoly).add Cj.one).sub h.toPoly)
end Cj
end GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
