-- Prove2me | Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:12:41.019567+00:00
-- url     : https://prove2.me/theorems/d4a7fcc9-31f1-51b4-a8a6-b976a57cfccb
-- title:
--   Congr Over Of Frame
-- statement:
--   Definitions and structural lemmas for Congr Over Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongrOverOfFrame.lean

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
namespace GlobalTheory.CompanionTheory.RswNoFrame
section Gen
variable {R : Type*} [CommRing R] (c : R →+* R)
def st {m n : Type*} (M : Matrix m n R) : Matrix n m R := (M.map c)ᵀ
variable {c}
def hyp (R : Type*) [CommRing R] (t : ℕ) : Matrix (Fin t ⊕ Fin t) (Fin t ⊕ Fin t) R := fromBlocks 0 1 1 0
def hsum {r : ℕ} (t : ℕ) (b : Matrix (Fin r) (Fin r) R) :
    Matrix ((Fin t ⊕ Fin t) ⊕ Fin r) ((Fin t ⊕ Fin t) ⊕ Fin r) R := fromBlocks (hyp R t) 0 0 b
end Gen
section Field
variable {E : Type*} [Field E]
def hhat {N r t : ℕ} (ε : (Fin t ⊕ Fin t) ⊕ Fin r ≃ Fin N) (b : Matrix (Fin r) (Fin r) E) :
    Matrix (Fin N) (Fin N) E := (hsum t b).submatrix ε.symm ε.symm
end Field
section Loc
variable {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (A : Type*) [CommRing A] [Algebra F A]
end Loc
section Ad
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.AdelicU GlobalTheory.MixModel
open PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def sgE (D : D7) : D.host.E ≃ₐ[D.host.F] D.host.E :=
  AlgEquiv.ofAlgHom D.sp.cm.sig D.sp.cm.sig (AlgHom.ext fun x => star_star x) (AlgHom.ext fun x => star_star x)
end Ad
end GlobalTheory.CompanionTheory.RswNoFrame


