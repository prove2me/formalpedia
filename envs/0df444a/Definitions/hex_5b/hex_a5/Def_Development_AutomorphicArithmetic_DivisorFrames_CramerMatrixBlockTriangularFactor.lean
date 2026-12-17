-- Prove2me | Definitions.hex_5b.hex_a5.Def_Development_AutomorphicArithmetic_DivisorFrames_CramerMatrixBlockTriangularFactor
-- name    : Development_AutomorphicArithmetic_DivisorFrames_CramerMatrixBlockTriangularFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:22:28.393376+00:00
-- url     : https://prove2.me/theorems/5ba56489-0f7e-508b-8a38-bb23355be43c
-- title:
--   Cramer Matrix Block Triangular Factor
-- statement:
--   Definitions and structural lemmas for Cramer Matrix Block Triangular Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/CramerMatrixBlockTriangularFactor.lean

import Definitions.hex_5f.hex_29.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootFrame
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.LineNorm
open Formalism.MainNotions.DIV.Cons (intO)
open scoped TensorProduct Matrix
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.RootFrame
def UpperTheory.lastRowCofactor {K : Type} [Field K] {n r : ℕ} (X : Matrix (Fin n) (Fin r) K) (σ : Fin r → Fin n)
    (k : Fin r) (j : Fin ((k : ℕ) + 1)) : K :=
  (-1) ^ ((k : ℕ) + (j : ℕ)) *
    (Matrix.of fun a l : Fin (k : ℕ) => X (σ (Fin.castLE k.2.le a)) (Fin.castLE k.2 (j.succAbove l))).det


