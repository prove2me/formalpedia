-- Prove2me | Definitions.hex_f0.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceNonsplitPlace
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:11:55.29048+00:00
-- url     : https://prove2.me/theorems/f0e6575f-b94e-5b6f-8f5b-275e8a897604
-- title:
--   Iwasawa Doubled Hermitian Space Nonsplit Place
-- statement:
--   Definitions and structural lemmas for Iwasawa Doubled Hermitian Space Nonsplit Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IwasawaDoubledHermitianSpaceNonsplitPlace.lean

import Mathlib
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_5e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoOneOfSummable
import Definitions.hex_05.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfValILeOne
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.InertIwasawa
section Algebra
open Matrix Formalism.UG GlobalTheory.Doubling
variable {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
section Ring
variable {O : Type} [CommRing O] {s : O →+* O}
end Ring
variable {A : Type} [CommRing A]
variable (A) in

def dCol (e : n ⊕ n ≃ ι) : Matrix ι n A := (fromRows 1 1 : Matrix (n ⊕ n) n A).submatrix e.symm id
variable (A) in

def fCol (e : n ⊕ n ≃ ι) : Matrix ι n A := (fromRows 1 0 : Matrix (n ⊕ n) n A).submatrix e.symm id
variable (e : n ⊕ n ≃ ι)
def HasFrames (O : Subring A) : Prop :=
  ∀ g : GL ι A, ∃ (k : GL ι O) (c : GL n A), g.1 * fCol A e = k.1.map O.subtype * fCol A e * c.1
end Algebra
section Place
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.LFun
end Place
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl Lat)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.InertIwasawa
end


