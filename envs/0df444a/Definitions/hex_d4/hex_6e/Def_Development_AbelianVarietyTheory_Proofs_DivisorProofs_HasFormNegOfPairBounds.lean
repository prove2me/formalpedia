-- Prove2me | Definitions.hex_d4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBounds
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFormNegOfPairBounds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:15:15.682002+00:00
-- url     : https://prove2.me/theorems/d46e7df9-cea5-528f-931c-847f60af7cf0
-- title:
--   Has Form Neg Of Pair Bounds
-- statement:
--   Definitions and structural lemmas for Has Form Neg Of Pair Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasFormNegOfPairBounds.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_1c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirFockAct1SubCasimirFockAct2
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg MvPolynomial
noncomputable section
namespace GlobalTheory.FockSecondSwap
variable {p q r s : ℕ}
def swapLn (p q r s : ℕ) : Ln p q r s ≃ Ln p q s r :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sumComm _ _)
def lsg (l : Ln p q r s) : ℂ := if linePos l then 1 else -1
def eps : Ix p q → ℂ := Sum.elim (fun _ => 1) (fun _ => -1)
def tJ (X : Mat p q) : Mat p q := Matrix.of fun a b => eps a * eps b * X b a
def swapM (Z : Matrix (Ln p q r s) (Ln p q r s) ℂ) : Matrix (Ln p q s r) (Ln p q s r) ℂ :=
  Matrix.of fun m m' => lsg ((swapLn p q r s).symm m') * lsg ((swapLn p q r s).symm m) *
    Z ((swapLn p q r s).symm m') ((swapLn p q r s).symm m)
end GlobalTheory.FockSecondSwap
namespace GlobalTheory.RealLift
open GlobalTheory.FockSecondSwap
end GlobalTheory.RealLift


