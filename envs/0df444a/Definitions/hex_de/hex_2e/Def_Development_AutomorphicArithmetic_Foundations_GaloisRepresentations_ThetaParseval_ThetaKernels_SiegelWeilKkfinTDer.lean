-- Prove2me | Definitions.hex_de.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKkfinTDer
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKkfinTDer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:38:51.910983+00:00
-- url     : https://prove2.me/theorems/de2e67ab-85e4-5260-a845-aaea18ba96af
-- title:
--   Siegel Weil Kkfin TDer
-- statement:
--   Definitions and structural lemmas for Siegel Weil Kkfin TDer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/SiegelWeilKkfinTDer.lean

import Definitions.hex_b9.hex_d2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_KFiniteVectors_CharacterQuadraticDerivativeZero
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
namespace PositivityTheory.SiegelWeilFormula.KK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ)
abbrev dg_k : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n) (AE F E) := diagCols (Fin d.n)
abbrev secondFrameColumns : Matrix (Fin d.n ⊕ Fin d.n) (Fin d.n) (AE F E) := incM F d.b.1.toCols₂
abbrev sp_k (x y : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)) : AF F :=
  symp (R := AF F) (cA σ) (-1) (incM F d.A.J) (dbl (incM F d.Y.J)) x y
def mZ_k (Z X : Mx F E d.m d.n) : ℝ :=
  Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F (_root_.PositivityTheory.SiegelWeilFormula.KK.sp_k d (X * (_root_.PositivityTheory.SiegelWeilFormula.KK.secondFrameColumns d)ᵀ) (Z * (_root_.PositivityTheory.SiegelWeilFormula.KK.dg_k d)ᵀ)))
variable {d}
end PositivityTheory.SiegelWeilFormula.KK
end
end


