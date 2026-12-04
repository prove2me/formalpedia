-- Prove2me | solution 1 for GlobalTheory.EigTie.EigParAt.evidence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:54:02.618822+00:00
-- url     : https://prove2.me/submissions/68818942-1bd0-45b2-bf18-6850284dd1b5

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_30.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Eps0UnramFrob
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicEmbeddingsConjugate
import Definitions.hex_52.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EmbeddingIntegralContinuous
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
import Definitions.hex_95.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodIdempotentFixesMemGoodTypeSpace
import Theorems.hex_ae.hex_8d.Thm_GlobalTheory_EigTie_IsEigSys_congr
import Theorems.hex_0e.hex_06.Thm_GlobalTheory_EigTie_fracMap_algebraMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cc.hex_98.Thm_GlobalTheory_Triple_IsChars_chiS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigTie
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.MainNotions.IntegralHeckeForms (HkIdx V0 Fm0 eG Eigsp)
open Formalism.MainNotions.BlochKatoReduction.Gen (goodE Tmat eps0 chiS)
open Formalism.L2.Host (HChar CharFrame embLL0)
open GlobalTheory.Triple (Reading embSide muBase heckeVal IsParam IsResidual FbAt jIdx)
open GlobalTheory.TripleGal (HkFrob)
open GlobalTheory.HeightCounting (RowSide)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE OnW)
open scoped TensorProduct
variable {D : D7}
variable (C : CharFrame D) (Rw : RowSide D) {X : NTw D.R D.host D.what₂ D.LL0 D.nd}
  (Y : NExp D.R D.host D.what₂ D.LL0 D.nd X)
variable {C Rw Y} {i : X.Tw} {b : Bool}
namespace GlobalTheory.EigTie
namespace EigParAt
theorem _root_.solution (h : EigParAt C Rw Y i) (ρ : Reading X i b) {j : ℕ} (hj : j ∈ Finset.Icc 1 D.R.m)
    {ev : ℕ → PlE D.host → X.O0 i}
    (hev : IsEigSys Y i j b fun k P => algebraMap (X.O i) (FractionRing (X.O i)) (algebraMap (X.O0 i) (X.O i) (ev k P))) :
    ∃ σ π, D.nd.goodRow σ ∧ D.what₂.isot j σ ≠ ⊥ ∧ IsRowPar Rw σ π ∧
      ∀ k P, HkIdx i k P → ρ.toC (ev k P) = heckeVal (muBase C (X.l i) (liftIdx hj)) π k P :=
  h b (CoefRead.ofReading ρ) j hj (fun k P => algebraMap (X.O0 i) (FractionRing (X.O0 i)) (ev k P))
    (hev.congr fun k P _ => (fracMap_algebraMap X i (ev k P)).symm)
end EigParAt
end GlobalTheory.EigTie
