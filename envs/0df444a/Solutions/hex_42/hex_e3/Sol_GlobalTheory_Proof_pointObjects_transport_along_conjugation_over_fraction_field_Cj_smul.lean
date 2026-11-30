-- Prove2me | solution 1 for GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field.Cj.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:36.865754+00:00
-- url     : https://prove2.me/submissions/a2327502-8c79-425d-8bd4-66b5193b89c8

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_df.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDeterminant
import Definitions.hex_00.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointObjectsTransportAlongConjugationOverFractio
import Theorems.hex_0e.hex_7b.Thm_GlobalTheory_Proof_pointObjects_transport_along_conjugation_over_fraction_field_map_smul_eq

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
theorem _root_.solution (c : A) (h : Cj f P a a') : Cj f P (c • a) (c • a') := by
  unfold Cj at *
  rw [map_smul_eq, map_smul_eq, Matrix.mul_smul, Matrix.smul_mul, h]
end Cj
end GlobalTheory.Proof.pointObjects_transport_along_conjugation_over_fraction_field
